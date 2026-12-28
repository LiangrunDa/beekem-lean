module

public import Proofs.BeeKEM.Security.CostRepeatMix

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {n q : Nat}

abbrev Side (P : Suite) (n : Nat) (i : Slot q) := Batch.Path.Side (Draw P q) n (i.val + 1)

abbrev Branch (P : Suite) (n : Nat) (i : Slot q) :=
  Path.Random P (Side P n i) n (width i)

abbrev Terminal (P : Suite) (n : Nat) (i : Slot q) :=
  Path.Output P (Side P n i) n (width i)

def rowCount (i : Slot q) := 1 + (i.val + 1) + 3

def bookCount (q : Nat) := (q + 2) + ∑ i : Slot q, rowCount i

def bookBound (q : Nat) := (q + 2) + (q + 1) * (1 + (q + 1) + 3)

theorem book_le (q : Nat) : bookCount q ≤ bookBound q := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Slot q, (1 + (q + 1) + 3) := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.add_le_add_right (Nat.add_le_add_left i.isLt 1) 3
    _ = _ := by simp [Slot]

def sideCount (i : Slot q) := 2 * bookCount q + (i.val + 1) + 2

def sideBound (q : Nat) := 2 * bookBound q + (q + 1) + 2

theorem side_le (i : Slot q) : sideCount i ≤ sideBound q :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (book_le q)) i.isLt) 2

def prepare (i : Slot q) (r : Tick Bool) : Tick Bool :=
  ⟨r.value, r.steps + 3 * sideCount i + 6⟩

variable (e : P.SK ↪ Bits n) (fill : P.SK) (A : Game.Player Bool (Pair.Response P n)) (k : Nat)

def runHK (b : Bool) (x : Choice (Branch (q := q) P n)) : Tick Bool :=
  let v := viewer e fill A k x.1 x.2.1
  prepare x.1 (Path.run (Path.hkrAt v) b x.2.2)

def runSE (b : Bool) (x : Choice (Branch (q := q) P n)) : Tick Bool :=
  let v := viewer e fill A k x.1 x.2.1
  prepare x.1 (Path.run (Path.cpaAt v) b x.2.2)

def runOutput (x : Choice (Terminal (q := q) P n)) : Tick Bool :=
  let v := viewer e fill A k x.1 x.2.1
  prepare x.1 (Path.output v x.2.2)

def steps (q : Nat) := Path.runBound 2 (q+1) (viewBound q) + 3 * sideBound q + 6

theorem prepare_steps (i : Slot q) {r : Tick Bool}
    (h : r.steps ≤ Path.runBound 2 (q + 1) (viewBound q)) :
    (prepare i r).steps ≤ steps q :=
  Nat.add_le_add_right (Nat.add_le_add h (Nat.mul_le_mul_left 3 (side_le i))) 6

theorem hk_steps (queries : Game.QueryBound A (q+1)) (b : Bool)
    (x : Choice (Branch (q := q) P n)) : (runHK e fill A k b x).steps ≤ steps q :=
  prepare_steps x.1 <| Path.hkr_steps (viewer_bound e fill A k x.1 x.2.1 queries)
    (width_le x.1) b x.2.2

theorem se_steps (queries : Game.QueryBound A (q+1)) (b : Bool)
    (x : Choice (Branch (q := q) P n)) : (runSE e fill A k b x).steps ≤ steps q :=
  prepare_steps x.1 <| Path.cpa_run_steps (viewer_bound e fill A k x.1 x.2.1 queries)
    (width_le x.1) b x.2.2

theorem output_steps (queries : Game.QueryBound A (q+1))
    (x : Choice (Terminal (q := q) P n)) : (runOutput e fill A k x).steps ≤ steps q :=
  prepare_steps x.1 <| Path.output_steps (viewer_bound e fill A k x.1 x.2.1 queries)
    (width_le x.1) x.2.2

theorem side_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ sideBound (q z)) :=
  let one := hq.add (PolyBound.const 1)
  let row := ((PolyBound.const 1).add one).add (PolyBound.const 3)
  let book := (hq.add (PolyBound.const 2)).add (one.mul row)
  (((PolyBound.const 2).mul book).add one).add (PolyBound.const 2)

theorem steps_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ steps (q z)) :=
  ((Path.run_poly (PolyBound.const 2) (hq.add (PolyBound.const 1)) (view_poly hq)).add
    ((PolyBound.const 3).mul (side_poly hq))).add (PolyBound.const 6)

structure Within (q unit bound : Nat) : Prop where
  hk : ∀ b (x : Choice (Branch (q := q) P n)), (runHK e fill A k b x).steps * unit ≤ bound
  se : ∀ b (x : Choice (Branch (q := q) P n)), (runSE e fill A k b x).steps * unit ≤ bound
  root : ∀ x : Choice (Terminal (q := q) P n), (runOutput e fill A k x).steps * unit ≤ bound

theorem within (queries : Game.QueryBound A (q+1)) (unit : Nat) :
    Within e fill A k q unit (steps q * unit) :=
  ⟨fun _ _ ↦ Nat.mul_le_mul_right _ (hk_steps e fill A k queries _ _),
   fun _ _ ↦ Nat.mul_le_mul_right _ (se_steps e fill A k queries _ _),
   fun _ ↦ Nat.mul_le_mul_right _ (output_steps e fill A k queries _)⟩

theorem uniform_time {q unit : Nat → Nat} (hq : PolyBound q) (hu : PolyBound unit) :
    ∃ bound, PolyBound bound ∧ ∀ z {P : Suite} {n : Nat} (e : P.SK ↪ Bits n) fill
      (A : Game.Player Bool (Pair.Response P n)) k, Game.QueryBound A (q z + 1) →
        Within e fill A k (q z) (unit z) (bound z) :=
  ⟨_, (steps_poly hq).mul hu, fun z _ _ e fill A k qry ↦ within e fill A k qry (unit z)⟩

end Proofs.BeeKEM.Security.Cost.Repeat
