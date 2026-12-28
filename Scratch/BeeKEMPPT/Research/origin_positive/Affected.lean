import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairSupport

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Run.Scene
open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open scoped BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

variable {P : ℕ → Suite} {bits m : ℕ → ℕ}
    {g : Run P bits TrialRun.Memory} (s : g.Scene)
    {run : TrialRun.Dual.Input → Word}

theorem book_same (v : OldAt (g := g)) :
    s.book v true = s.book v false ↔ g.secret s.a = g.proxy s.o s.pk := by
  constructor
  · intro h
    have e := congrArg (fun w => Fields.right (Fields.get w v.val)) h
    simp only [book,get_arr,pairCode,right_pair,sub,↓reduceIte,message] at e
    exact (g.S.e g.z).injective (List.ofFn_injective e)
  · intro h
    simp only [book,sub,h,ite_self]

theorem phases_first_iff (ha : g.A = TrialRun.phases g.S m g.q run)
    (v : OldAt (g := g)) (i : Slot (g := g)) :
    s.first v i true = s.first v i false ↔ g.secret s.a = g.proxy s.o s.pk := by
  rw [← s.book_same v]
  constructor
  · intro h
    unfold first player at h
    rw [ha] at h
    exact congrArg (fun x => x.1.2.2.1) h
  · intro h
    unfold first
    rw [h]

theorem phases_affected (ha : g.A = TrialRun.phases g.S m g.q run) :
    s.affected = if g.secret s.a = g.proxy s.o s.pk then 0
                 else (g.N g.z : ℝ) * ((g.q g.z + 1 : ℕ) : ℝ) := by
  by_cases h : g.secret s.a = g.proxy s.o s.pk <;>
    simp [affected,s.phases_first_iff ha,h,Slot,Wide.Slot,mul_add]

#print axioms book_same
#print axioms phases_first_iff
#print axioms phases_affected
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Run.Scene
