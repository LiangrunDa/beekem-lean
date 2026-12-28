module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalBuild

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

namespace Cells

variable {r s : Event m} {f : Axis m q → Prop}

namespace Local

open Family.Spot (Additive)
variable {F : Event m → ℝ} {τ : ℝ} {sgn : Bool}

theorem bound (add : Additive F) (nn : 0 ≤ τ)
    (stop : ¬ Fork (focus i) k R (Positive F sgn N k i τ) d p) :
    ∃ A : Fin (nodes m q d) → Table m q, ∀ B : Fin N → Table m q,
      (∀ t, initial B k i t → p t ∧ ¬∃ j, (defects (A j) k i t).card ≤ R) →
        oriented sgn F (initial B k i) ≤ leaves m q d * τ := by
  obtain ⟨S,e,num,small,inc⟩ := build (positive_empty add nn) positive_up stop
  obtain ⟨A,all⟩ := PartialCover.enumerate S num
  refine ⟨A,?_⟩
  intro B sub
  let g := fun w t ↦ initial B k i t ∧ e w t
  have uniq : Unique g := fun _ _ _ h j ↦ small.unique _ _ _ h.2 j.2
  rw [← count]
  refine total (oriented_add add sgn) uniq (fun t ↦ ⟨fun h ↦ ?_,fun ⟨_,yes⟩ ↦ yes.1⟩) ?_
  · have miss : ¬∃ T ∈ S, (defects T k i t).card ≤ R := by
      rintro ⟨T,mem,le⟩
      obtain ⟨j,rfl⟩ := all T mem
      exact (sub t h).2 ⟨j,le⟩
    obtain ⟨w,yes⟩ := inc t (sub t h).1 miss
    exact ⟨w,h,yes⟩
  intro w
  obtain ⟨C,eq⟩ := small.box w
  have same : g w = select B k i C := by
    funext t
    exact propext (and_congr_right fun _ ↦ eq t)
  rw [same]
  exact not_lt.mp fun large ↦ small.low w
    ⟨B,C,fun t hit ↦ ⟨(sub t hit.1).1,(eq t).mpr hit.2⟩,large⟩

end Local

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
