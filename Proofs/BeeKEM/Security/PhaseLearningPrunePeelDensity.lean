module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelBuckets
public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open MeasureTheory
open Joint (limits)
open Batch.Path (Sources)
open Residual (Amount magnitude)
open Lottery.Retry (mean mean_const)

section Point

variable {m q W k d B : Nat} (w : Odds d) (D : Buckets m q d)
    (L : Limits m q)

def Dense (B : Nat) : Prop := D.Separated L ∧ Heavy w B (request D L)

theorem dense_product (pos : 0 < B) :
    Dense w D L B ↔ D.Separated L ∧
      1/(B:ℝ) ≤ ∏ i ∈ Fraction.pins D L, ratio w i (D.marked L i) :=
  and_congr_right' (heavy_iff w D L pos)

theorem dense_iff (pos : 0 < B)
    (μ : Fin d → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (law : ∀ i b, (μ i).real {b} = ratio w i b) :
    Dense w D L B ↔
      1/(B:ℝ) ≤ (Measure.pi μ).real {x | L.Fits (Fraction.applyBits D x)} := by
  by_cases sep : D.Separated L
  · simp only [dense_product w D L pos,sep,true_and,Fraction.probability D L μ sep,law]
  have empty : {x | L.Fits (Fraction.applyBits D x)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ fit ↦ sep (D.separated_of_fit L fit)
  rw [empty,measureReal_empty]
  exact iff_of_false (fun yes ↦ sep yes.1) (not_le_of_gt (by positivity))

theorem dense_good {F : Feature m q W} {pool : Set (Trace m)}
    (ok : ∀ v ∈ pool, Dense w D (limits F k v) B) :
    Good F k B pool (action w (tests D F k)) :=
  good _ (fun v mem ↦ (ok v mem).2) (compatible _ (fun v mem ↦ (ok v mem).1))

end Point

variable {P : Nat → Suite} {bits m q h N W d B : Nat → Nat}

abbrev Tables (bits m q N d : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Buckets (m z) (q z) (d z)
abbrev Distributions (bits q N d : Nat → Nat) := ∀ z, Nat → Seeds bits q N z → Odds (d z)

variable (F : Fields bits m q N W) (D : Tables bits m q N d)
    (w : Distributions bits q N d)

def actions : Actions bits m q N :=
  fun z k u ↦ action (w z k u) (tests (D z k u) (F z k u) k)

def pool (B : Nat → Nat) (z k : Nat) (u : Seeds bits q N z) : Set (Trace (m z)) :=
  {v | Dense (w z k u) (D z k u) (limits (F z k u) k v) (B z)}

variable (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Every (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, Joint.scored k (Joint.outputs J hh K e f A z k u) ⊆ pool F D w B z k u

theorem Every.full (ok : Every F D w J hh K e f A B) :
    Peel.Full J hh K e f A F (actions F D w) B :=
  fun z k hk u ↦ dense_good _ _ fun _ yes ↦ ok z k hk u yes

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

noncomputable def misses (B : Nat → Nat) : Amount :=
  fun z k ↦ mean fun u : Seeds bits q N z ↦
    (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
      {ω | ¬ Joint.Eligible k (pool F D w B z k u) (Joint.outputs J hh K e f A z k u ω)}

theorem supported (B : Nat → Nat) :
    Peel.Supported J hh K e f A F (actions F D w) S B (misses F D w J hh K e f A S B) := by
  intro z k _
  unfold misses
  exact ⟨_,fun u ↦ ⟨pool F D w B z k u,dense_good _ _ (fun _ hit ↦ hit),le_rfl⟩,le_rfl⟩

theorem Every.rare (ok : Every F D w J hh K e f A B) :
    UniformSmall (magnitude (misses F D w J hh K e f A S B)) := by
  refine ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩
  have empty (u) : {ω | ¬ Joint.Eligible k (pool F D w B z k u)
      (Joint.outputs J hh K e f A z k u ω)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun ω miss ↦ miss (fun b win ↦ ok z k hk u ⟨win,ω,b,rfl⟩)
  simp only [magnitude,misses,empty,measureReal_empty,mean_const ((J z).nonempty (bits z))]
  simp

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product
