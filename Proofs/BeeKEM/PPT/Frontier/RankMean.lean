module

public import Proofs.BeeKEM.PPT.Frontier.RankTape

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Batch.Path (diff)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q r : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem sample_loss (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    {d : Nat → Nat} {R : Rule m q} (N : Nat → Nat) (u : Selects d R)
    (Y : ∀ z, Fin (Phase.Private.count (tape m q r N) z) →
      Derived.Tagged (P z) (bits z) (m z) (q z))
    (agree : ∀ z a v, Y z (Extra.join r (Sampler.bitsFor (bitsFor m q) N) z (a,v)) = X z a)
    (z k : Nat) :
    Records.loss S f Y (samples r N u) z k =
      mean fun a : Fin (Phase.Private.count r z) ↦ ∑ i : Wide.Slot (q z),
        mean fun v : Fin ((Phase.Private.count (bitsFor m q) z)^(N z)) ↦
          diff (Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (f z) k (X z a) i
            (S.S z) (fun t ↦ ∃ j, u.trial z k i t
              (finFunctionFinEquiv.symm v j) = true)) := by
  rw [Records.loss, Extra.split r (Sampler.bitsFor (bitsFor m q) N) z]
  apply congrArg mean
  funext a
  unfold samples
  simp only [agree, draw, Sampler.ticket_join]
  rw [Phase.Learning.mean_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Sampler.mean_equiv (Sampler.code (bitsFor m q) N z)
    (fun v ↦ diff (Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (f z) k (X z a)
      i (S.S z) (fun t ↦ ∃ j, u.trial z k i t
        (finFunctionFinEquiv.symm v j) = true)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking
