module

public import Proofs.BeeKEM.Security.PhaseCollect
public import Proofs.BeeKEM.Security.CommonAutoGames

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {X : Type} {P : Suite} {n m q h k L M N : Nat}

variable (C : X → Common.Menu m q L) (k : Nat)

def raw (mark : User m → Bool) (B : Observer P n m X) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (fill : P.SK) (pad : Bits n) (A : Wide.Player P n m)
    (coverage : Bool) :
    Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (L*(q+1)) :=
  let J := plan C (all m) k
  let T := (decideTree (q := q) mark hh fill (plain e) k (opening mark B A)).remember
  let pick := Adaptive.original J T
  if coverage then AllowedTargets.combine (Census.rawSet (rules C k) (Mass.any m) pick hh e fill A pad)
  else AllowedTargets.combine (Route.rawSet (rules C k) pick hh e fill A pad)

def flex (mark : Starts P m q) (B : Observers P n m q X) (hh : 0 < h)
    (enc : P.DK → Bits n) (fill : P.SK) (pad : Bits n) (A : Derived.Tagged P n m q)
    (coverage : Bool) :
    Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (L*(q+1)) :=
  let J := plan C (all m) k
  let T := trees k mark B A hh fill (derived enc)
  let pick := Adaptive.exported J T
  if coverage then AllowedTargets.combine (Census.flexSet (rules C k) (Mass.any m) pick hh enc fill A pad)
  else AllowedTargets.combine (Route.flexSet (rules C k) pick hh enc fill A pad)

end Proofs.BeeKEM.Security.Live.Phase.Auto
