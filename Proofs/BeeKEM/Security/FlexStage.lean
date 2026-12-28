module

public import Proofs.BeeKEM.Security.FlexProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex

open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N : Nat}

def cut (i : Fin h) (b : Bool) := if b then i.val else i.val+1

def block (fill : P.SK) (t : Tape P W n h N) : Path.Block P N :=
  (Pool.expand fill (t.1.1, t.2)).2

theorem place_refresh (fill : P.SK) (i : Fin h) (t : Tape P W n h N) :
    Pool.place fill (refresh i t).1.2 (refresh i t).1.1.2 =
      Function.update (Pool.place fill (view t).peer t.1.1.2) i (block fill t) :=
  congrArg Prod.snd (Pool.expand_refresh fill i (t.1.1, t.2)).symm

theorem replies_refresh (i : Fin h) (b : Bool) (t : Tape P W n h N) :
    replies i t.1 t.1.1.1.1.1.1
      (if b then P.share t.1.1.1.1.1.1 t.2.1.1.2 else t.1.2 i) =
    fun j ↦ if j.val < cut i b then (refresh i t).2 j
      else P.share (refresh i t).1.1.1.1.1.1 ((refresh i t).1.1.2 j).1.2 := by
  funext j
  by_cases eq : j = i
  · subst j
    cases b <;> simp [cut, replies, refresh, Pool.refresh]
  · have same : (j.val < cut i b) = (j.val < i.val) := by
      unfold cut
      split <;> apply propext <;> omega
    simp only [replies, ite_eq_right eq, same, refresh, Pool.refresh, Function.update_of_ne eq]

namespace Delivery

variable (D : Delivery P W n h N) (i : Fin h) (b : Bool) (t : Tape P W n h N)

def version : Version P :=
  let par := D.above i t.1 (view t)
  (view t).pack par.1
    (encrypt (P := P) (Batch.derived t b) (if b then par.2 else D.fill) t.2.2.2)

theorem version_eq :
    D.version i b t = Path.frames D.fill t.1.1.1.1.1.2
      (Function.update (Pool.place D.fill (view t).peer t.1.1.2) i (block D.fill t)) (cut i b) i := by
  simp only [Path.frames, Function.update_self, Path.parent_update _ _ _ _ le_rfl]
  cases b <;> simp only [cut, Bool.false_eq_true, ↓reduceIte, Nat.lt_succ_self,
    lt_self_iff_false] <;> rfl

theorem rebuild_eq :
    D.rebuild i t.1 (view t) (D.version i b t) =
      Path.frames D.fill (refresh i t).1.1.1.1.1.2
        (Pool.place D.fill (refresh i t).1.2 (refresh i t).1.1.2) (cut i b) := by
  rw [place_refresh]
  funext j
  by_cases eq : j = i
  · subst j
    rw [rebuild, Function.update_self]
    exact D.version_eq i b t
  · rw [rebuild, Function.update_of_ne eq]
    exact Path.frames_other D.fill t.1.1.1.1.1.2 (Pool.place D.fill (view t).peer t.1.1.2)
      i j eq (block D.fill t) (cut i b)
      (by unfold cut; split <;> omega) (by unfold cut; split <;> omega)

theorem evaluate_eq : D.evaluate i b b t = D.run (cut i b) (refresh i t) := by
  change D.observe (view t).peer t.1.1.1.2 t.1.1.1.1.1.1
    (D.rebuild i t.1 (view t) (D.version i b t))
    (replies i t.1 t.1.1.1.1.1.1
      (if b then P.share t.1.1.1.1.1.1 t.2.1.1.2 else t.1.2 i)) = _
  rw [D.rebuild_eq, replies_refresh]
  rfl

end Delivery
end Proofs.BeeKEM.Security.Flex
