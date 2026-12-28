module

public import Proofs.BeeKEM.Security.LinearPoolWideObserve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Meter

open Cost (Tick)
open IdealSecret

variable {P : Suite} {n m q h : Nat} (hh : 0 < h) (e : P.SK ↪ Bits n)
    (fill : P.SK) (k : Nat) (A : Player P n m) (i : Slot q)
    (pool : Index m q h → P.PK) (x : Side P n m q h) (vs : Fin h → Version P) (z : Bits n)

def row (b : Bool) : Tick Bool :=
  let setup := prepare fill i pool x.1.1 vs false
  let f := fullMode (if b then 0 else q+1) (Position.extend x.1.2 (e fill)) (answers e x.1.1 i z)
  let result := play setup.value hh k f true A
  ⟨result.value, setup.steps + result.steps + 8⟩

def terminal : Tick Bool :=
  let setup := prepare fill i pool x.1.1 vs true
  let f := singleMode x.1.2 (e fill) z (values e x.1.1) i
  let result := play setup.value hh k f false A
  ⟨result.value, setup.steps + result.steps + 8⟩

theorem row_value (b : Bool) :
    (row hh e fill k A i pool x vs z b).value =
      total k A (render hh fill i pool x.1.1 vs) x.1.2 (e fill) (answers e x.1.1 i z) b := by
  simp only [row, play_full, prepare_row]

theorem terminal_value :
    (terminal hh e fill k A i pool x vs z).value =
      score k A (terminalMachine hh fill i pool x.1.1 vs) i x.1.2 (e fill) z
        (values e x.1.1) := by
  simp only [terminal, play_single, prepare_root]

def rowCode (q : Nat) : Linear.Machine.Code (rowTest hh e fill k A q) :=
  fun j b ps ↦ {
    run := fun w _ _ v c ↦ row hh e fill k A j ps w v c b
    correct := fun w _ _ v c ↦ row_value hh e fill k A j ps w v c b }

def rootCode (q : Nat) : Linear.Machine.FinalCode (rootTest hh e fill k A q) :=
  fun j ps ↦ {
    run := fun w _ _ v c ↦ terminal hh e fill k A j ps w v c
    correct := fun w _ _ v c ↦ terminal_value hh e fill k A j ps w v c }

def bound (q h N : Nat) := prepareBound q h N + playBound q h N + 8

theorem row_limit (queries : Game.QueryBound A (q+1)) :
    Linear.Machine.Limited (rowCode hh e fill k A q) (bound q h (count m q h)) := by
  intro j b ps w _ _ v c
  exact Nat.add_le_add_right (Nat.add_le_add (prepare_steps fill j ps w.1.1 v false)
    (play_steps _ hh k (fullMode (if b then 0 else q+1) (Position.extend w.1.2 (e fill))
      (answers e w.1.1 j c)) true queries)) 8

theorem root_limit (queries : Game.QueryBound A (q+1)) :
    Linear.Machine.FinalLimited (rootCode hh e fill k A q) (bound q h (count m q h)) := by
  intro j ps w _ _ v c
  exact Nat.add_le_add_right (Nat.add_le_add (prepare_steps fill j ps w.1.1 v true)
    (play_steps _ hh k (singleMode w.1.2 (e fill) c (values e w.1.1) j) false queries)) 8

theorem bound_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z)) :=
  ((prepare_poly pq ph pn).add (play_poly pq ph pn)).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Wide.Meter
