module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedCells
public import Proofs.BeeKEM.Security.PhaseCostGroupedStage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)

open Wide.Select.Meter.Actor (Code)
open Phase.Meter (moveRaw moveFlex moveRaw_steps moveFlex_steps)
open Phase.Meter (Schedule staged staged_value staged_steps staged_within
  marked marked_value marked_steps marked_within price)
open Grouped.Meter (start)

variable {P : Suite} {σ : Type} {m n q N B h u v b : Nat}
    {J : Partition (q+1) N} (R : Schedule J)
    {D : Policy P m q h B} (V : Tick (Routine D))
    {F : Policy.Family P m q h B} (Z : Tick (Builder F))
    (k : Nat) (d : Seed n N (q+1)) (hh : 0 < h) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (fill : P.SK) (pad : Bits n)
    (A : Code P m n σ) (T : Actor.Tagged P m n q σ) (coverage : Bool)

def buildRaw : Tick (Raw.Machine.Code
    (D.original hh fill k pad e (stage J k d (A.player (q+1))) coverage)) :=
  let a := staged R k d A
  let code := Pack.Keyed.Meter.raw V.value hh fill k pad e a.value coverage
  let eq := congrArg (fun y ↦ D.original hh fill k pad e y coverage) (staged_value R k d A)
  ⟨moveRaw eq code,V.steps+a.steps+4⟩

def buildFlex : Tick (Flex.Machine.Code
    (Policy.exported F hh fill k pad e enc (fun t ↦ stage J k d (Actor.select T t)) coverage)) :=
  let a := Phase.Meter.marked R k d T
  let code := Pack.Keyed.Meter.flex Z.value hh fill k pad e enc a.value coverage
  let eq := congrArg (fun y ↦ Policy.exported F hh fill k pad e enc y coverage) (marked_value R k d T)
  ⟨moveFlex eq code,Z.steps+a.steps+4⟩

theorem buildRaw_steps (load : R.Within b) (cheap : V.steps ≤ v) :
    (buildRaw R V k d hh e fill pad A coverage).steps ≤ start n N q b v :=
  Nat.add_le_add_right (Nat.add_le_add cheap (staged_steps R k d A load)) 4

theorem buildFlex_steps (load : R.Within b) (cheap : Z.steps ≤ v) :
    (buildFlex R Z k d hh e enc fill pad T coverage).steps ≤ start n N q b v :=
  Nat.add_le_add_right (Nat.add_le_add cheap (marked_steps R k d T load)) 4

theorem buildRaw_cost (cheap : V.value.Within v) (active : A.Within (q+1) u) :
    Raw.Machine.Limited (buildRaw R V k d hh e fill pad A coverage).value
      (Pack.Keyed.Meter.cost n m q h B v (price (q+1) u 9) coverage) :=
  moveRaw_steps (congrArg (fun y ↦ D.original hh fill k pad e y coverage) (staged_value R k d A))
    (Pack.Keyed.Meter.raw_limited V.value hh fill k pad e (staged R k d A).value coverage cheap
      (staged_within R k d A active))

theorem buildFlex_cost (cheap : Builder.Within Z.value v) (active : Actor.Fits T u) :
    Flex.Machine.Limited (buildFlex R Z k d hh e enc fill pad T coverage).value
      (Pack.Keyed.Meter.cost n m q h B v (price (q+1) u 9) coverage) :=
  moveFlex_steps (congrArg (fun y ↦ Policy.exported F hh fill k pad e enc y coverage) (marked_value R k d T))
    (Pack.Keyed.Meter.flex_limited Z.value hh fill k pad e enc (Phase.Meter.marked R k d T).value coverage cheap
      (marked_within R k d T active))

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
