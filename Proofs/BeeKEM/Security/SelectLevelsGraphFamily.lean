module

public import Proofs.BeeKEM.Security.SelectLevelsGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Grouping m q)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def Sparse (S : Setup P bits) : Prop :=
  Negligible fun z ↦ Groups.coincidence (S.S z)

def flexClear (z k : Nat) (δ : ℝ≥0∞) :=
  ¬ Groups.PublicPath (p.part z k) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T.player 0 z)
    (T.d z).2.2.1 (S.S z) δ

def rawClear (z k : Nat) (δ : ℝ≥0∞) :=
  ¬ Groups.PublicPath (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) δ

noncomputable def flexPeak (z k : Nat) :=
  Groups.peak (p.part z k) (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    k (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z)

noncomputable def rawPeak (z k : Nat) :=
  Groups.peak (p.part z k) (hh z) (S.K z) (S.e z) Data.unchanged
    k (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z)

theorem flex_clear_iff : Passes q (flexClear hh S p T) ↔
    UniformSmall (fun z k ↦ flexPeak hh S p T z (clipped q z k)) :=
  passes_iff fun _ _ _ ↦ (not_congr (Groups.public_path_iff _ _ _ _ _ _ _ _ _ _)).trans not_lt

theorem raw_clear_iff : Passes q (rawClear hh S p A) ↔
    UniformSmall (fun z k ↦ rawPeak hh S p A z (clipped q z k)) :=
  passes_iff fun _ _ _ ↦ (not_congr (Groups.public_path_iff _ _ _ _ _ _ _ _ _ _)).trans not_lt

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (sparse : Sparse S)

section
variable [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]

theorem sparse_of_mass {δ : Nat → ℝ≥0∞} (small : Negligible δ)
    (mass : ∀ z (u : (P z).PK), (S.S z).pairs {y | y.1 = u} ≤ δ z) :
    Sparse S :=
  small.mono fun z ↦ Groups.coincidence_le _ (mass z)

include pm pq ph sparse

theorem repeats_small :
    UniformSmall (fun z _ ↦ Groups.repeats (S.S z) (m z) (q z) (h z)) := by
  have nc := Wide.Correct.count_poly pm pq ph
  have low : UniformSmall (fun z _ ↦ Groups.coincidence (S.S z)) :=
    ⟨_,sparse,fun _ _ _ ↦ le_rfl⟩
  exact (low.mul_poly (nc.mul nc)).mono fun _ _ _ ↦ Groups.repeats_le _ _ _ _

theorem graph_iff (v r : Nat → Nat → ℝ≥0∞)
    (lo : ∀ z k, v z k ≤ r z k + Groups.repeats (S.S z) (m z) (q z) (h z))
    (hi : ∀ z k, r z k ≤ ↑(Wide.count (m z) (q z) (h z)+1) *
      (v z k + Groups.repeats (S.S z) (m z) (q z) (h z))) :
    UniformSmall (fun z k ↦ r z (clipped q z k)) ↔
      UniformSmall (fun z k ↦ v z (clipped q z k)) := by
  have small := repeats_small S pm pq ph sparse
  have bound := (Wide.Correct.count_poly pm pq ph).add (PolyBound.const 1)
  exact ⟨fun ok ↦ (ok.add small).mono fun z k _ ↦ lo z _,
    fun ok ↦ ((ok.add small).mul_poly bound).mono fun z k _ ↦ hi z _⟩
end

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include pm pq ph sparse

theorem flex_graph_iff : FlexFrequent hh S p T ↔ Passes q (flexClear hh S p T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [flex_scan_iff hh S p T pm pq ph,flex_clear_iff,
    passes_iff (scan := flexScan hh S p T) (r := flexCritical hh S p T) (fun _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _)]
  apply graph_iff S pm pq ph sparse
  · intro z k
    exact Groups.peak_le _ _ _ _ _ _ _ _ _ ⟨T.d z,rfl,T.before z 0⟩
      (Actor.tagged_limit (fix T.player 0) z)
  intro z k
  exact Groups.critical_le_peak _ _ _ _ _ _ _ _ _ ⟨T.d z,rfl,T.before z 0⟩
    (Actor.tagged_limit (fix T.player 0) z)

theorem raw_graph_iff : RawFrequent hh S p A ↔ Passes q (rawClear hh S p A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [raw_scan_iff hh S p A pm pq ph,raw_clear_iff,
    passes_iff (scan := rawScan hh S p A) (r := rawCritical hh S p A) (fun _ _ ↦ Groups.reaches_iff _ _ _ _ _ _ _ _ _)]
  apply graph_iff S pm pq ph sparse
  · intro z k
    exact Groups.peak_le _ _ _ _ _ _ _ _ _ ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
      (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)
  intro z k
  exact Groups.critical_le_peak _ _ _ _ _ _ _ _ _ ⟨A.d z,rfl,fun _ ↦ A.before z 0⟩
    (fun _ ↦ Actor.originals_limit q (fix A.player 0) z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
