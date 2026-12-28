module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineInput

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

variable {R : Code F h → Transcript (User m)} {c d : Code F h}

def Causal (R : Code F h → Transcript (User m)) : Prop :=
  ∀ a c d, Agree a c.profile d.profile → Through q h (a+1) (R c) (R d)

def respond (hh : 0 < h) (R : Code F h → Transcript (User m)) (c : Code F h) : Code F h :=
  pick F hh (R c)

def solve (hh : 0 < h) (R : Code F h → Transcript (User m)) : Code F h :=
  (respond hh R)^[q+1] (Code.seed F hh)

namespace Causal

theorem step (causal : Causal R) (hh : 0 < h) {a : Nat}
    (e : Agree a c.profile d.profile) :
    Agree (a+1) (respond hh R c).profile (respond hh R d).profile :=
  pick_agree F hh (causal _ c d e)

theorem iter (causal : Causal R) (hh : 0 < h) (a : Nat) (c d : Code F h) :
    Agree a ((respond hh R)^[a] c).profile ((respond hh R)^[a] d).profile := by
  induction a with
  | zero => exact ⟨rfl,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
  | succ a ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact causal.step hh ih

theorem unique_iter (causal : Causal R) (hh : 0 < h) (c d : Code F h) :
    (respond hh R)^[q+1] c = (respond hh R)^[q+1] d :=
  Code.ext fun j ↦ (causal.iter hh (q+1) c d).keep j j.isLt

theorem solved (causal : Causal R) (hh : 0 < h) :
    respond hh R (solve hh R) = solve hh R := by
  unfold solve
  rw [← Function.iterate_succ_apply' (respond hh R) (q+1),Function.iterate_succ_apply (respond hh R) (q+1)]
  exact causal.unique_iter hh _ _

theorem fixed_iff (causal : Causal R) (hh : 0 < h) (c : Code F h) :
    pick F hh (R c) = c ↔ c = solve hh R := by
  refine ⟨fun e ↦ ?_,fun e ↦ by rw [e]; exact causal.solved hh⟩
  have eq : respond hh R c = c := e
  exact (Function.iterate_fixed eq (q+1)).symm.trans (causal.unique_iter hh _ _)

theorem sum (causal : Causal R) (hh : 0 < h) {α : Type} [AddCommMonoid α]
    (f : Code F h → α) :
    (∑ c, if pick F hh (R c) = c then f c else 0) = f (solve hh R) := by
  simp only [causal.fixed_iff hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Causal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
