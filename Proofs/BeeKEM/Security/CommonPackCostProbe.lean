module

public import Proofs.BeeKEM.Security.CommonPackCostComponent
public import Proofs.BeeKEM.Security.CommonPackProbe
public import Proofs.BeeKEM.Security.PhaseCostCollect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Route.Meter (Parts)
open AllowedTargets (combine)
open Phase.Meter (moveRaw moveFlex moveRaw_steps moveFlex_steps)

namespace Observation

variable {P : Suite} {σ : Type} {n m q h k L M B p u r a : Nat}
    {R : Decoder P n m q h L B} {J : Design m q k L M} {permit : Residual.Rule m}
    (C : Locator R) (V : Program J) (U : Checker permit)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (A : Code P m n σ) (T : Tagged P m n q σ)

def score : Parts (cell J) :=
  ⟨V.build,V.build_value,V.checked⟩

def probe : Parts (Mass.probe J permit) :=
  ⟨V.build,V.build_value,V.auditor U⟩

theorem score_within (limit : V.Within p) : (score V).Within p (Program.last q p) :=
  ⟨limit.build,V.checked_within limit⟩

theorem probe_within (limit : V.Within p) (check : U.Within q a) :
    (probe V U).Within p (Program.finalCost p a) :=
  ⟨limit.build,V.auditor_within U limit check⟩

def rawProbe : Raw.Machine.Code (combine
    (Components.original (Mass.probe J permit) k R hh fill pad e (Mass.track (A.player (q+1))))) :=
  moveRaw (congrArg (fun y ↦ combine (Components.original (Mass.probe J permit)
    k R hh fill pad e y)) (Compile.Track.track A (q+1)))
    (rawBatch C (probe V U) k hh fill pad e (Compile.Track.wrap A (q+1)))

def flexProbe : Flex.Machine.Code (combine
    (Components.exported (Mass.probe J permit) k R hh fill pad enc (Mass.tracked (select T)))) :=
  moveFlex (congrArg (fun y ↦ combine (Components.exported (Mass.probe J permit)
    k R hh fill pad enc y)) (Compile.Track.tracked T))
    (flexBatch C (probe V U) k hh fill pad enc (Compile.Track.labels T))

def cost (q h N p a r u : Nat) := total q h N p (Program.finalCost p a) r (u+4)

theorem rawProbe_steps (cheap : C.Within r) (limit : V.Within p) (check : U.Within q a)
    (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (rawProbe C V U hh fill pad e A) (cost q h (count m q h) p a r u) :=
  moveRaw_steps (congrArg (fun y ↦ combine (Components.original (Mass.probe J permit)
    k R hh fill pad e y)) (Compile.Track.track A (q+1)))
    (rawBatch_limited C (probe V U) k hh fill pad e (Compile.Track.wrap A (q+1)) cheap
      (probe_within V U limit check) (Compile.Track.within A acting))

theorem flexProbe_steps (cheap : C.Within r) (limit : V.Within p) (check : U.Within q a)
    (acting : Actor.Fits T u) :
    Flex.Machine.Limited (flexProbe C V U hh fill pad enc T) (cost q h (count m q h) p a r u) :=
  moveFlex_steps (congrArg (fun y ↦ combine (Components.exported (Mass.probe J permit)
    k R hh fill pad enc y)) (Compile.Track.tracked T))
    (flexBatch_limited C (probe V U) k hh fill pad enc (Compile.Track.labels T) cheap
      (probe_within V U limit check) (Compile.Track.fits T acting))

theorem cost_poly {q h N p a r u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pa : PolyBound a) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (q z) (h z) (N z) (p z) (a z) (r z) (u z)) :=
  let one := PolyBound.const 1
  total_poly pq ph pn pp ((((one.add pa).add one).add pp).add one) pr (pu.add (PolyBound.const 4))

end Observation

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
