module

public import Proofs.BeeKEM.Security.Flex

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex

open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N : Nat}

abbrev Tape (P : Suite) (W : Type) (n h N : Nat) :=
  Batch.Tape P (Private P W n h N) N

abbrev Extended (P : Suite) (W : Type) (n h N : Nat) :=
  Batch.Tape P (Private P W n h N) (N+1)

def tail {T : Type} (f : Fin (N+1) → T) : Fin N → T := fun j ↦ f j.succ

def remaining (y : Public P (N+1)) : Public P N := ⟨y.focus, tail y.peer⟩

def setAux (s : Pool.Private P W n h N) (pk : P.PK) : Pool.Private P W n h N :=
  ((((pk, s.1.1.1.2), s.1.1.2), s.1.2), s.2)

def adapt (i : Fin h) (s : Private P W n h N) (pk : P.PK) (key : P.DK) :
    Private P W n h N :=
  (setAux s.1 pk, Function.update s.2 i key)

def shrink (i : Fin h) (t : Extended P W n h N) : Tape P W n h N :=
  (adapt i t.1 ((view t).peer 0) (t.2.2.1 0),
    (t.2.1.1, tail t.2.1.2), tail t.2.2.1, tail t.2.2.2)

def refresh (i : Fin h) (t : Tape P W n h N) : Sample P W n h N :=
  (Pool.refresh i (t.1.1, t.2), t.1.2)

def replies (i : Fin h) (s : Private P W n h N) (aux : P.PK) (key : P.DK) (j : Fin h) : P.DK :=
  if j = i then key else if j.val < i.val then s.2 j else P.share aux (s.1.2 j).1.2

theorem replies_adapt (i : Fin h) (s : Private P W n h N) (aux : P.PK) (key rand : P.DK) :
    replies i (adapt i s aux rand) aux key = replies i s aux key := by
  funext j
  by_cases eq : j = i <;> simp [replies, eq, adapt, setAux]

namespace Delivery

variable (D : Delivery P W n h N) (i : Fin h)

def above (s : Private P W n h N) (y : Public P N) : Pair P :=
  Path.parent s.1.1.1.1.2 (Pool.place D.fill y.peer s.1.2) i

def rebuild (s : Private P W n h N) (y : Public P N) (v : Version P) : Fin h → Version P :=
  let blocks := Pool.place D.fill y.peer s.1.2
  Function.update (Path.frames D.fill s.1.1.1.1.2
    (Function.update blocks i (Path.disclose (P := P) (blocks i) y.focus)) i.val) i v

def inspect (s : Private P W n h N) (y : Public P N) (aux : P.PK)
    (ct : Fin N → P.CT) (key : P.DK) : Bool :=
  D.observe y.peer s.1.1.2 aux (D.rebuild i s y (y.pack (D.above i s y).1 ct))
    (replies i s aux key)

def nike : HKR P (Private P W n h N) where
  count := N+1
  finish s y coins keys :=
    let p := remaining y
    let ct := encrypt (P := P) (tail keys) (D.above i s p).2 (tail coins)
    D.inspect i s p (y.peer 0) ct (keys 0)

def se : CPA P (Private P W n h N) where
  count := N
  choose s y msg := if msg then (D.above i s y).2 else D.fill
  finish s y ct := D.inspect i s y s.1.1.1.1.1 ct (s.2 i)

theorem legal (len : P.SK → Nat) (same : ∀ m, len m = len D.fill) :
    (D.se i).EqualLength len :=
  fun _ _ ↦ same _

def evaluate (key msg : Bool) (t : Tape P W n h N) : Bool :=
  let aux := t.1.1.1.1.1.1
  let m := if msg then (D.above i t.1 (view t)).2 else D.fill
  let ct := encrypt (P := P) (Batch.derived t key) m t.2.2.2
  D.inspect i t.1 (view t) aux ct (if key then P.share aux t.2.1.1.2 else t.1.2 i)

theorem se_run (b : Bool) (t : Tape P W n h N) :
    (D.se i).run b t = D.evaluate i false b t := rfl

theorem nike_run (b : Bool) (t : Extended P W n h N) :
    (D.nike i).run b t = D.evaluate i b true (shrink i t) := by
  have eq (aux : P.PK) (key rand : P.DK) (y : Public P N) (ct : Fin N → P.CT) :
      D.inspect i (adapt i t.1 aux rand) y aux ct key = D.inspect i t.1 y aux ct key := by
    rw [inspect, replies_adapt]
    rfl
  cases b
  · simp only [evaluate, shrink, Bool.false_eq_true, ↓reduceIte, adapt, Function.update_self]
    exact (eq _ _ _ _ _).symm
  · exact (eq _ _ _ _ _).symm

end Delivery
end Proofs.BeeKEM.Security.Flex
