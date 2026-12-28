module

public import Proofs.BeeKEM.Security.PhaseCostAutoBatch
public import Proofs.BeeKEM.Security.PhaseCostStage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter (Kit)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (Code)
open Phase.Meter (moveRaw moveFlex moveRaw_steps moveFlex_steps)
open Cost (Tick)
open Phase.Meter (Schedule staged staged_value staged_steps staged_within
  marked marked_value marked_steps marked_within setupCost price)

variable {P : Suite} {X σ : Type} {m n q N L h u v b : Nat}
    {J : Partition (q+1) N} (R : Schedule J)
    (U : Tick (Kit P n m q L X Unit)) (V : Tick (Kit P n m q L X (Tags P q)))
    (k : Nat) (d : Seed n N (q+1)) (hh : 0 < h) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (fill : P.SK) (pad : Bits n)
    (A : Code P m n σ) (B : Actor.Tagged P m n q σ) (coverage : Bool)

def buildRaw : Tick (Raw.Machine.Code
    (raw U.value.menu k (U.value.initial ()) (U.value.look ()) hh e fill pad
      (stage J k d (A.player (q+1))) coverage)) :=
  let a := staged R k d A
  let localCode := plain U.value k hh e fill pad a.value coverage
  let eq := congrArg (fun y ↦ raw U.value.menu k (U.value.initial ()) (U.value.look ())
    hh e fill pad y coverage) (staged_value R k d A)
  ⟨moveRaw eq localCode,U.steps+a.steps+4⟩

def buildFlex : Tick (Flex.Machine.Code
    (flex V.value.menu k V.value.initial V.value.look hh enc fill pad
      (fun t ↦ stage J k d (Actor.select B t)) coverage)) :=
  let a := Phase.Meter.marked R k d B
  let localCode := exported V.value k hh enc fill pad a.value coverage
  let eq := congrArg (fun y ↦ flex V.value.menu k V.value.initial V.value.look
    hh enc fill pad y coverage) (marked_value R k d B)
  ⟨moveFlex eq localCode,V.steps+a.steps+4⟩

def start (n N q b v : Nat) := v + (setupCost n N (q+1) b + 5) + 4

theorem buildRaw_steps (load : R.Within b) (cheap : U.steps ≤ v) :
    (buildRaw R U k d hh e fill pad A coverage).steps ≤ start n N q b v :=
  Nat.add_le_add_right (Nat.add_le_add cheap (staged_steps R k d A load)) 4

theorem buildFlex_steps (load : R.Within b) (cheap : V.steps ≤ v) :
    (buildFlex R V k d hh enc fill pad B coverage).steps ≤ start n N q b v :=
  Nat.add_le_add_right (Nat.add_le_add cheap (marked_steps R k d B load)) 4

theorem buildRaw_cost (cheap : U.value.Within v) (active : A.Within (q+1) u) :
    Raw.Machine.Limited (buildRaw R U k d hh e fill pad A coverage).value
      (charge m q h (maskCost m q L v) (Kit.cost m q h L (price (q+1) u 9) v)
        (price (q+1) u 9) coverage) :=
  moveRaw_steps (congrArg (fun y ↦ raw U.value.menu k (U.value.initial ()) (U.value.look ())
    hh e fill pad y coverage) (staged_value R k d A)) <|
  plain_cost U.value k hh e fill pad (staged R k d A).value cheap
    (staged_within R k d A active) coverage

theorem buildFlex_cost (cheap : V.value.Within v) (active : Actor.Fits B u) :
    Flex.Machine.Limited (buildFlex R V k d hh enc fill pad B coverage).value
      (charge m q h (maskCost m q L v) (Kit.taggedCost m q h L (price (q+1) u 9) v)
        (price (q+1) u 9) coverage) :=
  moveFlex_steps (congrArg (fun y ↦ flex V.value.menu k V.value.initial V.value.look
    hh enc fill pad y coverage) (marked_value R k d B)) <|
  exported_cost V.value k hh enc fill pad (Phase.Meter.marked R k d B).value cheap
    (marked_within R k d B active) coverage

theorem start_poly {bits N q b v : Nat → Nat} (pn : PolyBound bits)
    (pN : Lottery.Short N) (pq : PolyBound q) (pb : PolyBound b) (pv : PolyBound v) :
    PolyBound (fun z ↦ start (bits z) (N z) (q z) (b z) (v z)) :=
  let init := Phase.Meter.setup_poly pn pN (pq.add (PolyBound.const 1)) pb
  (pv.add (init.add (PolyBound.const 5))).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
