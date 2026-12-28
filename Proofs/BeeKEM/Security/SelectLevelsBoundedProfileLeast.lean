module

public import Proofs.BeeKEM.Security.SelectLevelsBoundedProfileCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains required Feasible)
open Neighborhood (Coord value)

variable {E : Evidence m q h} {B M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h} {x : User m} {a : Coord m q}

open Grow (Reads)
open Select.Meter.Log (testAll testAll_steps testAll_value testBound test_poly)
variable {F : Grow.Checks m q}

def solve (F : Grow.Checks m q) (h : Nat) (i : Slot q) : Tick (Option (Profile m q)) :=
  let high := Grow.fill F h (q+1)
  let low := recover F h i
  ⟨if high.value.keep i = h then some low.value else none,high.steps+low.steps+4⟩

theorem solve_eq (hh : 0 < h) (ok : Reads (Evidence.byLog q h k t) F) (i : Slot q) :
    (solve F h i).value =
      if (Evidence.byLog q h k t).optimal.keep i = h then some (required hh i t) else none := by
  simp only [solve,Grow.fill_value ok]
  change (if (Evidence.byLog q h k t).optimal.keep i = h then some (recover F h i).value
    else none) = _
  split
  · next yes => exact congrArg some (recover_value hh ok yes)
  rfl

def solveFee (m q h u : Nat) :=
  Grow.fillFee m q h u (q+1) + recoverFee m q h u + 4

theorem solve_steps (small : ∀ M, (F M).steps ≤ u) (h : Nat) (i : Slot q) :
    (solve F h i).steps ≤ solveFee m q h u :=
  Nat.add_le_add_right (Nat.add_le_add (Grow.fill_steps small _ _) (recover_steps small h i)) _

theorem solve_poly {m q h u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound u) :
    PolyBound (fun z ↦ solveFee (m z) (q z) (h z) (u z)) :=
  ((Grow.fill_poly pm pq ph pu (pq.add (PolyBound.const 1))).add
    (recover_poly pm pq ph pu)).add (PolyBound.const 4)

open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly)
open Replay (anchor anchor_steps book_steps book_value bookFee book_poly checkBook
  checkBook_iff checkBook_steps check_poly)

def least (h : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Option (Profile m q)) :=
  let start := anchor t.log
  if start.value ≤ q+1 then
    let data := extract t.log
    let tags := HeaderLog.label (Evidence.separate m q h)
    let ms := Replay.book tags t.dag t.log
    let res := solve (fun M ↦ checkBook tags M 0 ms.value data.value) h i
    ⟨res.value,start.steps + 3 + (data.steps + ms.steps + res.steps + 4)⟩
  else ⟨none,start.steps + 3⟩

theorem least_value (hh : 0 < h) (small : (anchor t.log).value ≤ q+1) :
    (least h i t).value =
      if (Evidence.byLog q h 0 t).optimal.keep i = h then some (required hh i t) else none := by
  simp only [least,small,ite_true,extract_value,book_value]
  exact solve_eq hh (k := 0) (fun M ↦ checkBook_iff _ M 0 t) i

theorem least_some (hh : 0 < h) (small : (anchor t.log).value ≤ q+1)
    (ready : Feasible h i t) : (least h i t).value = some (required hh i t) := by
  unfold Feasible at ready
  rw [least_value hh small,ite_eq_left ready]

def fee (m q h : Nat) := Lottery.Audit.readBound (q+1) + 3 +
  (extractBound (q+1) + bookFee q + solveFee m q h (Replay.checkFee q (count m q h)) + 4)

theorem least_steps (h : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (least h i t).steps ≤ fee m q h := by
  have start := Nat.add_le_add_right (anchor_steps t.log len) 3
  unfold least fee
  dsimp only
  split
  next small =>
    have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
      rw [extract_value]
      exact Meter.Log.fits len views
    refine Nat.add_le_add start (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (extract_steps len) (book_steps _ _ _ len small)) (solve_steps ?_ h i)) 4)
    intro M
    rw [book_value]
    exact checkBook_steps _ M 0 t fit
  exact start.trans (Nat.le_add_right _ _)

theorem poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ fee (m z) (q z) (h z)) :=
  let len := pq.add (PolyBound.const 1)
  let cost := check_poly pq (Wide.Correct.count_poly pm pq ph)
  ((Lottery.Audit.read_poly len).add (PolyBound.const 3)).add
    ((((extract_poly len).add (book_poly pq)).add (solve_poly pm pq ph cost)).add
      (PolyBound.const 4))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile
