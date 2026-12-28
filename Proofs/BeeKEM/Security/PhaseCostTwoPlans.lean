module

public import Proofs.BeeKEM.Security.PhaseLearningTwoPlan
public import Proofs.BeeKEM.Security.PhaseCostGreedyFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two

variable {bits m q N W : Nat → Nat}

def plans (F : Fields bits m q N W) : Plans bits m q N (fun _ ↦ 2) W :=
  fun z k d ↦ plan (F z k d)

theorem plans_apply (F : Fields bits m q N W) (z k : Nat) (d : Seeds bits q N z) :
    plans F z k d = plan (F z k d) := rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two
