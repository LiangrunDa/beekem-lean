module

public import Proofs.BeeKEM.Security.SelectLevelsNamesHeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open HeaderLog

theorem send {d : Tree (User m) (Header.labels (Address m q h))}
    (ok : d.Perfect) (small : d.depth < h) {e e' : Roster.Event (User m)}
    (left : Roster.eventAt t.log j = some e) (right : Roster.eventAt r.log j = some e')
    (same : (step t j).map (rename f) = step r j) :
    msg f.toEmbedding ((action (addr q h f) t.log j).send (Header.keys _) d) =
      (action id r.log j).send (Header.keys _) (tree f.toEmbedding d) := by
  simp only [step,left,right,Option.map_some,Option.some.injEq] at same
  rw [action,left,action,right]
  have paths (u : User m) : (tree f.toEmbedding d).direct (f u) = d.direct u :=
    direct f.toEmbedding d u
  have plans (u : User m) (τ : Tape (Header.labels (Address m q h))) :
      (tree f.toEmbedding d).plan (Header.keys _) (f u) τ = d.plan (Header.keys _) u τ :=
    plan f.toEmbedding d _ u τ
  cases e <;> cases e' <;> simp only [effect,rename,Change.add.injEq,Change.remove.injEq,
    Change.update.injEq,reduceCtorEq] at same
  · subst_vars
    rfl
  · subst_vars
    simp only [Action.send,msg,paths,Equiv.toEmbedding_apply]
  subst_vars
  simp only [Action.send,msg,paths,plans,strip_plan ok small,Equiv.toEmbedding_apply]

theorem Same.issued (eq : Same f (i.val+1) t r) (first : Replay.RealLog q hh k t)
    (second : Replay.RealLog q hh k' r) (one : IsUpdate t.log (i.val+1))
    (two : IsUpdate r.log (i.val+1)) (mem : j ∈ t.dag.atEvent (i.val+1)) :
    IsUpdate t.log j ↔ IsUpdate r.log j := by
  rw [Cone.is_update first one mem,Cone.is_update second two (eq.view ▸ mem)]
  have x := eq.action _ mem
  unfold step at x
  rw [← Cone.action_at first one mem,← Cone.action_at second two (eq.view ▸ mem)] at x ⊢
  generalize Cone.Stamp.act (Cone.stamp (i.val+1) t) j = e at x ⊢
  generalize Cone.Stamp.act (Cone.stamp (i.val+1) r) j = e' at x ⊢
  cases e <;> cases e' <;> simp [effect,rename] at x ⊢

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
