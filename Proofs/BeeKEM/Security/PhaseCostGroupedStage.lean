module

public import Proofs.BeeKEM.Security.CommonPackCostBlock
public import Proofs.BeeKEM.Security.PhaseCostStage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Meter (UnitCode)
open Cost (Tick)
open Lottery (Short)

open Wide.Select.Meter.Actor (Code)
open Phase.Meter (moveRaw moveFlex moveRaw_steps moveFlex_steps)
open Phase.Meter (Schedule staged staged_value staged_steps staged_within
  marked marked_value marked_steps marked_within setupCost price)

variable {P : Suite} {σ : Type} {m n q N B h u v b : Nat}
    {J : Partition (q+1) N} (R : Schedule J)
    {D : Pack.Block m q B} (V : Tick (UnitCode D))
    (k : Nat) (d : Seed n N (q+1)) (hh : 0 < h) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (fill : P.SK) (pad : Bits n)
    (A : Code P m n σ) (T : Actor.Tagged P m n q σ) (coverage : Bool)

def buildRaw : Tick (Raw.Machine.Code
    (D.original hh fill k pad e (stage J k d (A.player (q+1))) coverage)) :=
  let a := staged R k d A
  let code := V.value.raw hh fill k pad e a.value coverage
  let eq := congrArg (fun y ↦ D.original hh fill k pad e y coverage) (staged_value R k d A)
  ⟨moveRaw eq code,V.steps+a.steps+4⟩

def buildFlex : Tick (Flex.Machine.Code
    (D.exported hh fill k pad e enc (fun t ↦ stage J k d (Actor.select T t)) coverage)) :=
  let a := Phase.Meter.marked R k d T
  let code := V.value.flex hh fill k pad e enc a.value coverage
  let eq := congrArg (fun y ↦ D.exported hh fill k pad e enc y coverage) (marked_value R k d T)
  ⟨moveFlex eq code,V.steps+a.steps+4⟩

def start (n N q b v : Nat) := v + (setupCost n N (q+1) b + 5) + 4

theorem buildRaw_steps (load : R.Within b) (cheap : V.steps ≤ v) :
    (buildRaw R V k d hh e fill pad A coverage).steps ≤ start n N q b v :=
  Nat.add_le_add_right (Nat.add_le_add cheap (staged_steps R k d A load)) 4

theorem buildFlex_steps (load : R.Within b) (cheap : V.steps ≤ v) :
    (buildFlex R V k d hh e enc fill pad T coverage).steps ≤ start n N q b v :=
  Nat.add_le_add_right (Nat.add_le_add cheap (marked_steps R k d T load)) 4

theorem buildRaw_cost (cheap : V.value.Within v) (active : A.Within (q+1) u) :
    Raw.Machine.Limited (buildRaw R V k d hh e fill pad A coverage).value
      (UnitCode.cost n m q h B v (price (q+1) u 9) coverage) :=
  moveRaw_steps (congrArg (fun y ↦ D.original hh fill k pad e y coverage) (staged_value R k d A))
    (V.value.raw_limited hh fill k pad e (staged R k d A).value coverage cheap
      (staged_within R k d A active))

theorem buildFlex_cost (cheap : V.value.Within v) (active : Actor.Fits T u) :
    Flex.Machine.Limited (buildFlex R V k d hh e enc fill pad T coverage).value
      (UnitCode.cost n m q h B v (price (q+1) u 9) coverage) :=
  moveFlex_steps (congrArg (fun y ↦ D.exported hh fill k pad e enc y coverage) (marked_value R k d T))
    (V.value.flex_limited hh fill k pad e enc (Phase.Meter.marked R k d T).value coverage cheap
      (marked_within R k d T active))

theorem start_poly {bits N q b v : Nat → Nat} (pn : PolyBound bits)
    (pN : Short N) (pq : PolyBound q) (pb : PolyBound b) (pv : PolyBound v) :
    PolyBound (fun z ↦ start (bits z) (N z) (q z) (b z) (v z)) :=
  let init := Phase.Meter.setup_poly pn pN (pq.add (PolyBound.const 1)) pb
  (pv.add (init.add (PolyBound.const 5))).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter
