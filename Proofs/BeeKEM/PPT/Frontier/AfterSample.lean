module

public import Proofs.BeeKEM.PPT.Frontier.AfterDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.After

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Batch.Path (diff)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q r : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

open Ranking (tape draw bitsFor)

def samples (m q r N d : Nat → Nat) : Records.Criteria m q (tape m q r N) :=
  fun z k a i t ↦ ∃ j, probe (Varying.positive q z) k i t (d z) (draw m q r N z a j) = true

def priced (m q r d : Nat → Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ Fits (Varying.positive q z) k i t (d z)

theorem sample_loss (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (N d : Nat → Nat)
    (Y : ∀ z, Fin (Phase.Private.count (tape m q r N) z) →
      Derived.Tagged (P z) (bits z) (m z) (q z))
    (agree : ∀ z a v, Y z (Extra.join r (Sampler.bitsFor (bitsFor m q) N) z (a,v)) = X z a)
    (z k : Nat) :
    Records.loss S f Y (samples m q r N d) z k =
      mean fun a : Fin (Phase.Private.count r z) ↦ ∑ i : Wide.Slot (q z),
        mean fun v : Fin ((Phase.Private.count (bitsFor m q) z)^(N z)) ↦
          diff (Groups.publicMiss (Varying.positive q z) (S.K z) (S.e z) (f z) k (X z a) i
            (S.S z) (fun t ↦ ∃ j, probe (Varying.positive q z) k i t (d z)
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
      i (S.S z) (fun t ↦ ∃ j, probe (Varying.positive q z) k i t (d z)
        (finFunctionFinEquiv.symm v j) = true)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.After
