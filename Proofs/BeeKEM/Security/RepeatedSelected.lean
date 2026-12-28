module

public import Proofs.BeeKEM.Security.RepeatedRender
public import Proofs.BeeKEM.Security.LiveAuthorReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {K : Keys P} {u : Bool} {i : Slot q} {x : Sample P i}
    {e : P.SK ↪ Bits n} {A : Game.Player Bool (Pair.Response P n)} {k : Nat}

theorem locate (v : Valid K (overlay K u i x))
    (ok : Allowed K e k A (overlay K u i x)) (t : Nat → Bits n) :
    (generate q K e).targetAuthor A k i.val (overlay K u i x) t =
      (((machine u i x.1.2 (shown i x)).tree A k).locate i.val
        (other e i x.1.2) t).map Public.Root.author :=
  congrArg (Option.map Public.Root.author) <|
    (generate q K e).target_congr (overlay K u i x) ok
      (machine_initial K e u x) (machine_patch v e) (other_eq v e) t

theorem matches_hit (v : Valid K (overlay K u i x))
    (ok : Allowed K e k A (overlay K u i x)) (t : Position.Prefix (Bits n) (i.val+1))
    (pad : Bits n)
    (hit : (generate q K e).targetAuthor A k i.val (overlay K u i x) (Position.extend t pad) =
      some u) :
    (render e u i x.1.2 (shown i x) t).Matches k A pad (generate q K e)
      (i.val, overlay K u i x, t) (e x.1.1.2.2) := by
  let D := generate q K e
  let y := overlay K u i x
  let s := render e u i x.1.2 (shown i x) t
  have initial := machine_initial K e u x
  have many : (D.publicInputs y).Multi k A (Root y) := ok
  refine ⟨rfl, rfl, congrArg (fun f ↦ A (.inl (.ready f))) initial, ?_, ?_⟩
  · intro z _
    apply many.along initial (machine_patch v e)
    intro p hp ne
    change D.rootOutput y p = Public.offTarget i.val pad (other e i x.1.2) p
    rw [Public.offTarget, dite_eq_right ne, other_eq v e p hp]
  · intro p _ h
    obtain ⟨op, hp⟩ := Data.multi_hit many h
    have eq : p.author = u := by
      change (D.targetRoot y k A i.val (Position.extend t pad)).map Public.Root.author = some u at hit
      change D.targetRoot y k A i.val (Position.extend t pad) = some p at h
      rw [h, Option.map_some, Option.some.injEq] at hit
      exact hit
    exact selected_key v e p hp eq op

theorem select_eq (fill : P.SK) (v : Valid K (overlay K u i x))
    (ok : Allowed K e k A (overlay K u i x)) (t : Position.Prefix (Bits n) (i.val+1)) :
    (generate q K e).authorSelect A k u (e fill) (i.val, overlay K u i x, t) =
      (replay e u i fill A k).selected (attach x t) := by
  let y := overlay K u i x
  let D := generate q K e
  let p := (machine u i x.1.2 (shown i x)).tree A k
  let s := render e u i x.1.2 (shown i x) t
  let r := Position.extend t (e fill)
  change (if D.targetAuthor A k i.val y r = some u then
      Position.select (D.controller.tree A k) Public.visible (e fill) (i.val,y,t) else none) =
    (if (p.locate i.val (other e i x.1.2) r).map Public.Root.author = some u then
      s.resume k A (e fill) else none).map (fun next ↦ (e x.1.1.2.2, next))
  have same : D.targetAuthor A k i.val y r =
      (p.locate i.val (other e i x.1.2) r).map Public.Root.author := locate v ok r
  rw [← same]
  split
  · rename_i hit
    exact (matches_hit v ok t (e fill) hit).select
  · rfl

end Proofs.BeeKEM.Security.Live.Repeated
