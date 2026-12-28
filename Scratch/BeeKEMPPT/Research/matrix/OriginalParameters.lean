import Scratch.BeeKEMPPT.Research.matrix.OriginalMachine
import Scratch.BeeKEMPPT.Research.global.TrialTape
import Proofs.BeeKEM.Security.VaryProtocol

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide PPT PPT.Frontier Product
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {σ : Type} {τ : ℕ → Type}
    (S : Setup P bits) (W : Wire P) (T : Phase.Private.Tagged P bits m q τ r)
    (A : Indexed.Family σ)

def ImplementsFamily : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i w,
    Implements S W z (Varying.positive q z) (localActor T z a) k i w
      (TrialTape.join S z a w) (A k i.val)

variable {S W T A}

theorem ImplementsFamily.sim (ok : ImplementsFamily S W T A) :
    ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a i w,
      Replay S z (Varying.positive q z) (localActor T z a) k i w
        (Projection.model S W (A k i.val) z (Varying.height q z)
          (Wide.count (m z) (q z) (Varying.height q z)) (TrialTape.join S z a w)
          (fun _ ↦ Varying.positive q z)) := by
  intro z k pos cap a i w
  exact (ok z k pos cap a i w).replay_model (Select.Meter.Actor.select_queries _) (Nat.lt_succ_self _)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
