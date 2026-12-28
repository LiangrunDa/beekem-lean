module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkExtract

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Pinned.Ancestry (groups audit)

theorem one_close {f g : Amount}
    (close : Residual.Close (fun z k ↦ f z (clipped q z k)) (fun z k ↦ g z (clipped q z k))) :
    Residual.Close (fun z _ ↦ f z 1) (fun z _ ↦ g z 1) := by
  obtain ⟨ε,small,le⟩ := close
  refine ⟨ε,small,fun z _ _ ↦ ?_⟩
  have eq : clipped q z 1 = 1 := min_eq_left (by omega)
  simpa only [magnitude,eq] using le z 1 le_rfl

theorem one_bound {f g : Amount}
    (close : Residual.Close (fun z _ ↦ f z 1) (fun z _ ↦ g z 1)) :
    ∃ ε, Negligible ε ∧ ∀ z, magnitude f z 1 ≤ ε z + magnitude g z 1 := by
  obtain ⟨ε,small,le⟩ := close
  refine ⟨ε,small,fun z ↦ le_trans ?_ (add_le_add_left (le z 1 le_rfl) _)⟩
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le (f z 1 - g z 1) (g z 1)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

section
variable (sec : WithRegistration S q reveal (taggedMenu pm pq S))
include sec

theorem flex_bound (a : TaggedRun P bits m q) :
    ∃ (j : Tokens m q) (c : TaggedRun P bits m q) (ε : Nat → ℝ≥0∞),
      c.flags = a.flags ∧ c.C.d = a.C.d ∧ FlexMarked hh S c j ∧ Negligible ε ∧
      ∀ z, flexKI S hh a.C.player z 1 ≤
        ε z + ((groups pm pq).size z : ℝ≥0∞) * flexKI S hh c.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have sparse := (Folded.Threshold.checked ok.bits sec).1
  have near := (Pinned.Ancestry.real pm pq a.C.d).flex_active (hh := hh) pm pq room sparse a.C
  have link := close_trans (flex_close pm pq room ok sec a) (one_close near).symm
  obtain ⟨ε,small,low⟩ := one_bound link
  obtain ⟨j,c,flags,target,report,le⟩ := flex_extract (hh := hh) (S := S) pm pq a
  refine ⟨j,c,ε,flags,target,report,small,fun z ↦ ?_⟩
  rw [Phase.Private.flex_eq S hh a.C.player]
  exact (low z).trans (add_le_add_right (le z) _)

end

section
variable (sec : WithRegistration S q reveal (plainMenu pm pq S))
    (out : ∀ a : PlainRun P bits m q, RandomBits.Unary.Root S.S S.T q S.e (plainRoot pm pq S a))
include sec out

theorem raw_bound (a : PlainRun P bits m q) :
    ∃ (j : Tokens m q) (c : PlainRun P bits m q) (ε : Nat → ℝ≥0∞),
      c.flags = a.flags ∧ c.C.d = a.C.d ∧ RawMarked hh S c j ∧ Negligible ε ∧
      ∀ z, rawKI S hh a.C.player q z 1 ≤
        ε z + ((groups pm pq).size z : ℝ≥0∞) * rawKI S hh c.C.player q z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have sparse := (Folded.Threshold.checked ok.bits sec).1
  have near := (Pinned.Ancestry.real pm pq a.C.d).raw_active (hh := hh) pm pq room sparse a.C
  have link := close_trans (raw_close pm pq room ok sec out a) (one_close near).symm
  obtain ⟨ε,small,low⟩ := one_bound link
  obtain ⟨j,c,flags,target,report,le⟩ := raw_extract (hh := hh) (S := S) pm pq a
  refine ⟨j,c,ε,flags,target,report,small,fun z ↦ ?_⟩
  rw [Phase.Private.raw_eq S hh a.C.player]
  exact (low z).trans (add_le_add_right (le z) _)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
