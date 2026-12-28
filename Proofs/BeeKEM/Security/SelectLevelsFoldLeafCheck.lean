module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLeafMask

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

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits testAll testAll_steps testBound testAll_value test_poly)

def earlier (i : Slot q) (j : Slot q) : Prop :=
  Fintype.equivFin (Slot q) j < Fintype.equivFin (Slot q) i

noncomputable def prior (i : Slot q) : Slot q → Bool := by
  classical
  exact fun j ↦ decide (earlier i j)

variable (B : Fin N → Table m q) (k : Nat) (t : Transcript (User m))
    (i : Slot q) (C : Mask m q)

def others (early : Slot q → Bool) := testAll (q+1) fun j ↦
  let y := reject B k j t
  ⟨!(early j && y.value),y.steps + 4⟩

def screen (early : Slot q → Bool) : Tick Bool :=
  let hit := reject B k i t
  let prev := others B k t early
  let box := inspect C k t
  ⟨hit.value && prev.value && box.value,hit.steps + prev.steps + box.steps + 4⟩

theorem missed_iff (guess : t.guess = true) (j : Slot q) :
    (reject B k j t).value = true ↔ missed B k j t :=
  (and_iff_right guess).symm.trans (reject_iff _ _ _ _)

theorem first_iff (guess : t.guess = true) :
    (reject B k i t).value = true ∧ (others B k t (prior i)).value = true ↔
      First (missed B k) i t := by
  classical
  have pr (j : Slot q) : prior i j = true ↔ earlier i j := by
    unfold prior
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  simp only [others,testAll_value,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,pr,
    earlier,missed_iff B k t guess,First]

theorem screen_iff (log : Timing.Actual t.dag t.log) :
    t.guess = true ∧ (screen B k t i C (prior i)).value = true ↔ select B k i C t := by
  rw [screen,Bool.and_eq_true,Bool.and_eq_true,inspect_iff]
  constructor
  · rintro ⟨yes,h,box⟩
    exact ⟨⟨log,(first_iff B k t i yes).mp h⟩,box⟩
  rintro ⟨⟨_,h⟩,box⟩
  have yes := h.1.1.1.2
  exact ⟨yes,(first_iff B k t i yes).mpr h,box⟩

def fee (m q N : Nat) := testFee m q N + 1 +
  testBound (q+1) (testFee m q N + 1 + 4) + inspectFee m q (q+1) + 4

theorem steps (early : Slot q → Bool) (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (screen B k t i C early).steps ≤ fee m q N := by
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (reject_steps B k i t len views)
    (testAll_steps ?_)) (inspect_steps C k len views)) 4
  exact fun j ↦ Nat.add_le_add_right (reject_steps B k j t len views) 4

theorem poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ fee (m z) (q z) (N z)) :=
  let s := (test_poly_fee pm pq pn).add (PolyBound.const 1)
  let h := pq.add (PolyBound.const 1)
  ((s.add (test_poly h (s.add (PolyBound.const 4)))).add
    (inspect_poly pm pq h)).add (PolyBound.const 4)

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
