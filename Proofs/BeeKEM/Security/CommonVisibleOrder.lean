module

public import Proofs.BeeKEM.Security.CommonVisibleLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

def reveal (N : Mask m q) (z : Inputs P m q h) : Table P m q h
  | .inl u => if N.initial u then z.privateView (.registered u) else
      (z.privateView (.localKey u)).1
  | .inr (.inl (j,l)) => z.privateView (.dummy j) l
  | .inr (.inr (j,l)) => if N.row j then z.publicView j l else
      ((z.privateView (.epoch j)).1 l).1

theorem reveal_real (N : Mask m q) (x : Draw P m q h) :
    reveal N (tape x) = table x := by
  funext a
  rcases a with u | ⟨i,l⟩ | ⟨i,l⟩
  · cases h : N.initial u <;> simp [reveal,h,tape,Adaptive.tape,init,table]
  · rfl
  · cases h : N.row i <;> simp [reveal,h,tape,Adaptive.tape,Adaptive.readEpoch,posted,focus,table]

theorem reveal_eq {N : Mask m q} {x y : Inputs P m q h} (ok : Agree N x y) :
    reveal N x = reveal N y := by
  funext a
  rcases a with u | ⟨i,l⟩ | ⟨i,l⟩
  · rw [reveal, reveal]
    by_cases hu : N.initial u = true
    · erw [ite_eq_left hu, ite_eq_left hu]
      exact ok.1 (.registered u) hu
    · erw [ite_eq_right hu, ite_eq_right hu, ok.1 (.localKey u) (by simp [Adaptive.Field.allowed, hu])]
  · rw [reveal, reveal, ok.1 (.dummy i) rfl]
  · rw [reveal, reveal]
    split
    · rw [ok.2 i ‹_›]
    · rw [ok.1 (.epoch i) (by simp [Adaptive.Field.allowed, ‹¬ N.row i = true›])]

theorem reveal_mark {N T : Mask m q} (x : Inputs P m q h) {a : Address m q h}
    (same : N.mark a = T.mark a) : reveal N x a = reveal T x a := by
  rcases a with u | ⟨i,l⟩ | ⟨i,l⟩
  · rw [reveal, reveal, show N.initial u = T.initial u from same]
  · rfl
  · rw [reveal, reveal, show N.row i = T.row i from same]

abbrev Layout (P : Suite) (m q h : Nat) := Table P m q h → Mask m q

def Before (order : Address m q h → Nat) (a : Address m q h)
    (x y : Table P m q h) : Prop := ∀ b, order b < order a → x b = y b

structure Ordered (C : Layout P m q h) (order : Address m q h → Nat) (d : Nat) : Prop where
  bound : ∀ a, order a < d
  prior : ∀ a x y, Before order a x y → (C x).mark a = (C y).mark a

variable (C : Layout P m q h) (z : Inputs P m q h)

def step (t : Table P m q h) := reveal (C t) z

def recover (d : Nat) : Table P m q h :=
  (step C z)^[d] (reveal ⟨fun _ ↦ false, fun _ ↦ false⟩ z)

variable {C} {order : Address m q h → Nat} {d : Nat}

theorem Ordered.unique (ok : Ordered C order d) (u v : Table P m q h) :
    (step C z)^[d] u = (step C z)^[d] v := by
  suffices aux : ∀ k a, order a < k → (step C z)^[k] u a = (step C z)^[k] v a from
    funext fun a ↦ aux d a (ok.bound a)
  intro k
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact reveal_mark z (ok.prior a _ _ fun b hb ↦ ih b (by omega))

theorem Ordered.fixed (ok : Ordered C order d) :
    step C z (recover C z d) = recover C z d := by
  rw [recover, ← Function.iterate_succ_apply' (step C z), Function.iterate_succ_apply]
  exact ok.unique z _ _

theorem Ordered.recover_eq (ok : Ordered C order d) (t : Table P m q h)
    (fix : step C z t = t) : recover C z d = t :=
  (ok.unique z _ t).trans (Function.iterate_fixed fix d)

theorem Ordered.real (ok : Ordered C order d) (x : Draw P m q h) :
    recover C (tape x) d = table x :=
  ok.recover_eq _ _ (reveal_real _ x)

theorem Ordered.local_eq (ok : Ordered C order d) (y : Inputs P m q h)
    (same : Agree (C (recover C z d)) z y) : recover C z d = recover C y d :=
  (ok.recover_eq y _ ((reveal_eq same).symm.trans (ok.fixed z))).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
