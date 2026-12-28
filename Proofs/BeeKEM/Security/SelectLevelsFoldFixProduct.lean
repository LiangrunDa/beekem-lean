module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixCount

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

noncomputable def product (B : Fin N → Table m q) (R : Nat) (a : Fin (N * width m q R)) : Table m q :=
  let p := finProdFinEquiv.symm a
  patch (B p.1) ((Fintype.equivFin (Note m q R)).symm p.2)

theorem product_iff (B : Fin N → Table m q) (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) :
    (∃ a, Matches (product B R a) k i t) ↔ ∃ j, (defects (B j) k i t).card ≤ R := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨_,(repair_iff _ log hit).mp ⟨_,yes⟩⟩
  rintro ⟨j,le⟩
  obtain ⟨w,yes⟩ := (repair_iff _ log hit).mpr le
  refine ⟨finProdFinEquiv (j,(Fintype.equivFin _) w),?_⟩
  simpa only [product,Equiv.symm_apply_apply] using yes

theorem distance {B : Table m q} {s : Finset (User m)} :
    defects B k i t ⊆ s ↔ ∀ x ∉ s, RightAt B k i t x := by
  constructor
  · exact fun sub _ no ↦ sound_at.mp fun bad ↦ no (sub bad)
  intro ok x bad
  by_contra no
  exact sound_at.mpr (ok x no) bad

theorem all_skip :
    defects (fun _ _ ↦ true) k i t = payers k i t := by
  ext x
  rw [← not_iff_not,sound_at,payer_iff,RightAt]
  simp

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
