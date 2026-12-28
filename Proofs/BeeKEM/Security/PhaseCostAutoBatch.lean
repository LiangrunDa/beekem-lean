module

public import Proofs.BeeKEM.Security.PhaseCostAutoCell

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter (Kit)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (Code)
open Phase.Meter (moveRaw moveFlex moveRaw_steps moveFlex_steps)
open Compile (Program)
open Route.Meter (piece rawBatch flexBatch piece_within rawBatch_limited flexBatch_limited)
open Census.Meter (inspect inspect_within)
open AllowedTargets (combine)

variable {P : Suite} {X I σ : Type} {m n q L h u v : Nat}
    (F : Kit P n m q L X I) (U : Kit P n m q L X Unit)
    (V : Kit P n m q L X (Tags P q)) (k : Nat) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (fill : P.SK) (pad : Bits n)
    (A : Code P m n σ) (B : Actor.Tagged P m n q σ)

def plain : (coverage : Bool) → Raw.Machine.Code
    (raw U.menu k (U.initial ()) (U.look ()) hh e fill pad (A.player (q+1)) coverage)
  | false => moveRaw (plain_score U k hh e fill pad A)
      (rawBatch (pick := U.plainPick hh fill e k A)
        (piece (compile U k)) (U.rawCode hh fill e k A) hh e fill k A pad)
  | true => moveRaw (plain_coverage U k hh e fill pad A)
      (rawBatch (pick := U.plainPick hh fill e k A)
        (inspect (compile U k) (Compile.Checker.unconditional m))
        (U.rawCode hh fill e k A) hh e fill k (Compile.Track.wrap A (q+1)) pad)

def exported : (coverage : Bool) → Flex.Machine.Code
    (flex V.menu k V.initial V.look hh enc fill pad (Actor.select B) coverage)
  | false => moveFlex (tag_score V k hh enc fill pad B)
      (flexBatch (piece (compile V k)) (V.flexCode hh fill enc k B) hh enc fill k B pad)
  | true => moveFlex (tag_coverage V k hh enc fill pad B)
      (flexBatch (inspect (compile V k) (Compile.Checker.unconditional m))
        (V.flexCode hh fill enc k B) hh enc fill k (Compile.Track.labels B) pad)

def charge (m q h p r u : Nat) : Bool → Nat
  | false => Route.Meter.price q h (count m q h) p (Program.last q p) r u + 8
  | true => Route.Meter.price q h (count m q h) p (Program.finalCost p 1) r (u+4) + 8

theorem plain_cost (cheap : U.Within v) (active : A.Within (q+1) u) (coverage : Bool) :
    Raw.Machine.Limited (plain U k hh e fill pad A coverage)
      (charge m q h (maskCost m q L v) (Kit.cost m q h L u v) u coverage) := by
  have parts := compile_cost U k cheap
  have pick := fun r ↦ U.raw_within hh fill e k A r cheap active
  cases coverage
  · exact moveRaw_steps (plain_score U k hh e fill pad A)
      (rawBatch_limited (pick := U.plainPick hh fill e k A)
        (piece (compile U k)) (U.rawCode hh fill e k A) hh e fill k A pad
        (fun s ↦ piece_within _ s parts) pick active)
  · exact moveRaw_steps (plain_coverage U k hh e fill pad A)
      (rawBatch_limited (pick := U.plainPick hh fill e k A)
        (inspect (compile U k) (Compile.Checker.unconditional m))
        (U.rawCode hh fill e k A) hh e fill k (Compile.Track.wrap A (q+1)) pad
        (fun s ↦ inspect_within _ _ s parts Compile.Checker.unconditional_within)
        pick (Compile.Track.within _ active))

theorem exported_cost (cheap : V.Within v) (active : Actor.Fits B u) (coverage : Bool) :
    Flex.Machine.Limited (exported V k hh enc fill pad B coverage)
      (charge m q h (maskCost m q L v) (Kit.taggedCost m q h L u v) u coverage) := by
  have parts := compile_cost V k cheap
  have pick := fun r ↦ V.flex_within hh fill enc k B r cheap active
  cases coverage
  · exact moveFlex_steps (tag_score V k hh enc fill pad B)
      (flexBatch_limited (piece (compile V k)) (V.flexCode hh fill enc k B) hh enc fill k B pad
        (fun s ↦ piece_within _ s parts) pick active)
  · exact moveFlex_steps (tag_coverage V k hh enc fill pad B)
      (flexBatch_limited (inspect (compile V k) (Compile.Checker.unconditional m))
        (V.flexCode hh fill enc k B) hh enc fill k (Compile.Track.labels B) pad
        (fun s ↦ inspect_within _ _ s parts Compile.Checker.unconditional_within)
        pick (Compile.Track.fits _ active))

section Poly

variable {m q h L p r u v : Nat → Nat}

theorem charge_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound u) (coverage : Bool) :
    PolyBound (fun z ↦ charge (m z) (q z) (h z) (p z) (r z) (u z) coverage) := by
  cases coverage
  · exact Route.Meter.cost_poly pm pq ph pp pr pu
  · exact Census.Meter.cost_poly pm pq ph pp (PolyBound.const 1) pr pu

theorem mask_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) (pv : PolyBound v) :
    PolyBound (fun z ↦ maskCost (m z) (q z) (L z) (v z)) :=
  (Prefix.Meter.menuCost_poly pm pq pl pv (PolyBound.const 1)).add (PolyBound.const 3)

end Poly

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
