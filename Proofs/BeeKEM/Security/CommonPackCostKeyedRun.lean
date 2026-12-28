module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedPick
public import Proofs.BeeKEM.Security.CommonKeyedTests
public import Proofs.BeeKEM.Security.CommonPackCostProbe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Select.Meter (register register_value register_steps)
open Pack.Meter (replay_log replay_value replay_steps replayCost replay_poly)

variable {P : Suite} {σ : Type} {m q h B n p u : Nat}
    {D : Policy P m q h B} {F : Policy.Family P m q h B}
    (V : Routine D) (Z : Builder F) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (A : Tagged P m n q σ) (pad : Bits n) (e : P.SK ↪ Bits n) (probe : Bool)
    (j : Slot q) (b : Bool) (i : Fin B) (v : Input P n m q h) (r : Fin (Size m q B))

namespace Routine

def judge (T : Table P m q h) :
    (flag : Bool) → Checker (Policy.cells (fun _ ↦ D) k flag r v.tags T).test
  | false => (V.program T k).checked r
  | true => (V.program T k).auditor (Checker.unconditional m) r

def finalCost (q w : Nat) : Bool → Nat
  | false => Program.last q w
  | true => Program.finalCost w 1

theorem judge_within (limit : V.Within p) (T : Table P m q h) :
    (V.judge k v r T probe).Within q (finalCost q (price m q B p) probe) := by
  cases probe
  · exact (V.program T k).checked_within (V.program_within T k limit) r
  · exact (V.program T k).auditor_within (Checker.unconditional m)
      (V.program_within T k limit) Checker.unconditional_within r

def candidate : Tick Bool :=
  let M := build r
  if M.value.row j then
    let T := register M.value j v.pool v.side.1.1.1 v.frames
    let tr := Pack.Meter.replay M.value hh g fill k pad A j b v
    let y := (V.judge k v r T.value probe).run tr.value
    ⟨y.value,M.steps+T.steps+tr.steps+y.steps+9⟩
  else ⟨false,M.steps+4⟩

theorem candidate_value :
    (V.candidate hh g fill k A pad probe j b v r).value =
      Keyed.active mask (Policy.cells (fun _ ↦ D) k probe)
        k hh g fill (Actor.select A) pad j b r v := by
  simp only [candidate,build_value,register_value,Checker.correct,replay_value,
    Keyed.active,Policy.cells_mask]
  split
  · rw [observe_eq,Policy.cells_mask]
    rfl
  · rfl

def candidateCost (m q h B p u : Nat) (probe : Bool) :=
  buildCost m q + (count m q h*19+3) + replayCost q h (count m q h) u +
    finalCost q (price m q B p) probe + 9

theorem candidate_steps (limit : V.Within p) (active : Actor.Fits A u) :
    (V.candidate hh g fill k A pad probe j b v r).steps ≤ candidateCost m q h B p u probe := by
  have a := build_steps r
  simp only [candidate,candidateCost]
  split
  · let M := (build r).value
    have keys := register_steps M j v.pool v.side.1.1.1 v.frames
    have tr := replay_steps M hh g fill k pad A j b v active
    have log := replay_log M hh g fill k pad A j b v
    have check := V.judge_within k probe v r limit
      (register M j v.pool v.side.1.1.1 v.frames).value _ log.1 log.2
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a keys) tr) check) 9
  · dsimp only
    omega

def evaluate : Tick Bool :=
  (V.checked hh g fill k A pad e).answer j b i v (V.candidate hh g fill k A pad probe j b v)

theorem evaluate_value :
    (V.evaluate hh g fill k A pad e probe j b i v).value =
      Pack.run (Policy.locate (fun _ ↦ D) hh g fill k (Actor.select A) pad e)
        (Keyed.active mask (Policy.cells (fun _ ↦ D) k probe) k hh g fill (Actor.select A) pad)
        j b i v :=
  (V.checked hh g fill k A pad e).answer_value j b i v _ _
    (V.candidate_value hh g fill k A pad probe j b v)

def fee (n m q h B p u : Nat) (probe : Bool) :=
  findCost n m q h p u + findCost n m q h p u + candidateCost m q h B p u probe + 7

theorem evaluate_steps (limit : V.Within p) (active : Actor.Fits A u) :
    (V.evaluate hh g fill k A pad e probe j b i v).steps ≤ fee n m q h B p u probe :=
  (V.checked hh g fill k A pad e).answer_steps j b i v _
    (V.checked_within hh g fill k A pad e limit active)
    (fun s ↦ V.candidate_steps hh g fill k A pad probe j b v s limit active)

end Routine

namespace Builder

def run : Tick Bool :=
  let choice := Z v.tags
  let y := choice.value.evaluate hh g fill k A pad e probe j b i v
  ⟨y.value,choice.steps+y.steps+4⟩

theorem run_value :
    (run Z hh g fill k A pad e probe j b i v).value =
      Pack.run (Policy.locate F hh g fill k (Actor.select A) pad e)
        (Keyed.active mask (Policy.cells F k probe) k hh g fill (Actor.select A) pad)
        j b i v := by
  simp only [run,Routine.evaluate_value,Pack.run,Policy.locate,checked_eq]
  rfl

def fee (n m q h B p u : Nat) (probe : Bool) := p + Routine.fee n m q h B p u probe + 4

theorem run_steps (limit : Within Z p) (active : Actor.Fits A u) :
    (run Z hh g fill k A pad e probe j b i v).steps ≤ fee n m q h B p u probe :=
  Nat.add_le_add_right (Nat.add_le_add (limit v.tags).1
    ((Z v.tags).value.evaluate_steps hh g fill k A pad e probe j b i v (limit v.tags).2 active)) 4

theorem fee_poly {n m q h B p u : Nat → Nat}
    (pn : PolyBound n) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pb : PolyBound B) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ fee (n z) (m z) (q z) (h z) (B z) (p z) (u z) probe) := by
  let one := PolyBound.const 1
  let height := pq.add one
  let size := (pm.add one).add height
  let init := (Select.Meter.Log.fill_poly size (PolyBound.const 8)).add (PolyBound.const 8)
  let tableSize := sizes_poly pm pq ph
  let tableCost := (tableSize.mul (PolyBound.const 19)).add (PolyBound.const 3)
  let play := replay_poly pq ph tableSize pu
  let program := Routine.price_poly pm pq pb pp
  have test : PolyBound (fun z ↦ Routine.finalCost (q z)
      (Routine.price (m z) (q z) (B z) (p z)) probe) := by
    cases probe
    · exact (((Cost.check_poly height height).add (PolyBound.const 2)).add program).add one
    · exact ((((one.add one).add one).add program).add one)
  let candidate := (((init.add tableCost).add play).add test).add (PolyBound.const 9)
  let locate := Routine.findCost_poly pn pm pq ph pp pu
  let result := ((locate.add locate).add candidate).add (PolyBound.const 7)
  exact (pp.add result).add (PolyBound.const 4)

end Builder

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
