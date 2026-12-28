module

public import Proofs.BeeKEM.Security.PathInput
public import Proofs.BeeKEM.Security.FiniteRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Delivery

open IdealSecret

variable {P : Suite} {h n : Nat} {W : Type} (D : Delivery P W n h)
  (width : Fin h → Nat)

def rebuild (i : Fin h) (x : Sample P W n width) (p : Public P (width i)) (v : Version P) :
    Fin h → Version P :=
  Function.update (frames D.fill x.1.1.1.2
    (Function.update x.2 i (disclose (P := P) (x.2 i) p.focus)) i.val) i v

def context (b : Bool) (i : Fin h) : Context P (Sample P W n width) where
  count := width i
  parent x _ := (parent x.1.1.1.2 x.2 i).1
  message x _ real := if real then (parent x.1.1.1.2 x.2 i).2 else D.fill
  observe x p v := D.inspect b x.1 (D.rebuild width i x p v)

theorem legal (b : Bool) (i : Fin h) (len : P.SK → Nat)
    (fixed : ∀ m, len m = len D.fill) :
    (D.context width b i).se.EqualLength len := by
  intro w p
  exact fixed _

theorem version_eq (b : Bool) (i : Fin h) (real : Bool)
    (x : Sample P W n width) (a : Block P (width i)) :
    (D.context width b i).version real real (x, a) =
      frames D.fill x.1.1.1.2 (Function.update x.2 i a) (if real then i.val else i.val + 1) i := by
  simp only [frames, Function.update_self, parent_update _ _ _ _ le_rfl]
  cases real <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_succ_self, lt_self_iff_false] <;> rfl

theorem rebuild_eq (b : Bool) (i : Fin h) (real : Bool)
    (x : Sample P W n width) (a : Block P (width i)) :
    D.rebuild width i x (view (P := P) (r := width i) (x, a))
        ((D.context width b i).version real real (x, a)) =
      frames D.fill x.1.1.1.2 (Function.update x.2 i a) (if real then i.val else i.val + 1) := by
  funext j
  by_cases e : j = i
  · subst j
    rw [rebuild, Function.update_self, D.version_eq]
  · rw [rebuild, Function.update_of_ne e]
    exact frames_other _ _ _ _ _ e a _ (by split <;> omega) (by split <;> omega)

theorem accept_eq (b : Bool) (i : Fin h) (real : Bool)
    (t : Tape P (Sample P W n width) (width i)) :
    (D.context width b i).accept real real t =
      D.run (if real then i.val else i.val + 1) b (FiniteRefresh.refresh
        (X := fun j ↦ Block P (width j)) i t) := by
  exact congrArg (D.inspect b t.1.1) (D.rebuild_eq width b i real t.1 t.2)

end Proofs.BeeKEM.Security.Batch.Path.Delivery
