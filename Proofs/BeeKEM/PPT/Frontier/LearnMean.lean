module

public import Proofs.BeeKEM.PPT.Frontier.LearnBook
public import Proofs.BeeKEM.PPT.Frontier.LearnRecord

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Batch.Path (diff)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q r : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem sample_loss (S : Setup P bits) (flex : Bool) (X : Players P bits m q r)
    (N : Nat → Nat) (Y : Players P bits m q (tape S m q r N))
    (agree : ∀ z k a v, Y z k (Extra.join r (extra S m q N) z (a,v)) = X z k a)
    (z k : Nat) :
    Records.loss S (mode S flex m q) (fun z ↦ Y z k) (sampled S flex X N) z k =
      mean fun a : Fin (Phase.Private.count r z) ↦ ∑ i : Wide.Slot (q z),
        mean fun v : Fin ((2 ^ width S m q z)^(N z)) ↦
          diff (Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (mode S flex m q z)
            k (X z k a) i (S.S z) (fun x ↦ Every (Q := q z) (Varying.positive q z) k x ∧
              found S flex X z k a i (N z) v x)) := by
  rw [Records.loss,Extra.split r (extra S m q N) z]
  refine congrArg mean (funext fun a ↦ ?_)
  unfold sampled
  simp only [agree,label,Sampler.ticket_join]
  rw [Phase.Learning.mean_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Sampler.mean_equiv (Sampler.code (width S m q) N z)
    (fun v ↦ diff (Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (mode S flex m q z)
      k (X z k a) i (S.S z) (fun x ↦ Every (Q := q z) (Varying.positive q z) k x ∧
        found S flex X z k a i (N z) v x)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
