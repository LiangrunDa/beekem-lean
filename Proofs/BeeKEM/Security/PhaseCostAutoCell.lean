module

public import Proofs.BeeKEM.Security.PhaseCostCollect
public import Proofs.BeeKEM.Security.PhaseScheme
public import Proofs.BeeKEM.Security.CommonCostAutoFamily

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

def localDesign := extend (Prefix.Meter.capped F.menu (all m) k)

def compile : ∀ i, Program (localDesign F k i) :=
  Adaptive.Meter.extra (Prefix.Meter.program F.source (Compile.unrestricted m) k)

def maskCost (m q L v : Nat) := Prefix.Meter.menuCost m q L v 1 + 3

theorem compile_cost (cheap : F.Within v) :
    ∀ i, (compile F k i).Within (maskCost m q L v) :=
  Adaptive.Meter.extra_within _ (Prefix.Meter.program_within F.source (Compile.unrestricted m)
    k cheap.build Compile.AccessCode.unrestricted_within)

theorem plain_score :
    (combine fun s ↦ Route.rawCells (fun i ↦ cell (localDesign U k i) s)
      (U.plainPick hh fill e k A s) hh e fill k (A.player (q+1)) pad) =
    raw U.menu k (U.initial ()) (U.look ()) hh e fill pad (A.player (q+1)) false := by
  change _ = combine (Route.rawSet (extend (U.design k)) (U.plainPick hh fill e k A)
    hh e fill (A.player (q+1)) pad)
  apply congrArg combine
  funext s
  apply Census.Meter.raw_eq
  intro j ps x
  exact congrArg (fun J ↦ cell J s) (U.raw_eq hh fill e k A s j ps x)

theorem plain_coverage :
    (combine fun s ↦ Route.rawCells (Census.observe (localDesign U k) (Mass.any m) s)
      (U.plainPick hh fill e k A s) hh e fill k ((Compile.Track.wrap A (q+1)).player (q+1)) pad) =
    raw U.menu k (U.initial ()) (U.look ()) hh e fill pad (A.player (q+1)) true := by
  change _ = combine (Census.rawSet (extend (U.design k)) (Mass.any m) (U.plainPick hh fill e k A)
    hh e fill (A.player (q+1)) pad)
  simp only [Compile.Track.track]
  apply congrArg combine
  funext s
  apply Census.Meter.raw_eq
  intro j ps x
  exact congrArg (fun J ↦ Mass.probe J (Mass.any m) s) (U.raw_eq hh fill e k A s j ps x)

theorem tag_score :
    (combine fun s ↦ Route.flexCells (fun i ↦ cell (localDesign V k i) s)
      (V.tagPick hh fill enc k B s) hh enc fill k (Actor.select B) pad) =
    flex V.menu k V.initial V.look hh enc fill pad (Actor.select B) false := by
  change _ = combine (Route.flexSet (extend (V.design k)) (V.tagPick hh fill enc k B)
    hh enc fill (Actor.select B) pad)
  apply congrArg combine
  funext s
  apply Census.Meter.flex_eq
  intro j ps x a
  exact congrArg (fun J ↦ cell J s) (V.flex_eq hh fill enc k B s j ps x a)

theorem tag_coverage :
    (combine fun s ↦ Route.flexCells (Census.observe (localDesign V k) (Mass.any m) s)
      (V.tagPick hh fill enc k B s) hh enc fill k (Actor.select (Compile.Track.labels B)) pad) =
    flex V.menu k V.initial V.look hh enc fill pad (Actor.select B) true := by
  change _ = combine (Census.flexSet (extend (V.design k)) (Mass.any m) (V.tagPick hh fill enc k B)
    hh enc fill (Actor.select B) pad)
  simp only [Compile.Track.tracked]
  apply congrArg combine
  funext s
  apply Census.Meter.flex_eq
  intro j ps x a
  exact congrArg (fun J ↦ Mass.probe J (Mass.any m) s) (V.flex_eq hh fill enc k B s j ps x a)

end Proofs.BeeKEM.Security.Live.Phase.Auto.Meter
