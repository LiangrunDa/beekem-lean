module

public import Proofs.BeeKEM.PPT.Frontier.TallyBody
public import Proofs.BeeKEM.PPT.Frontier.TallyContrast
public import Proofs.BeeKEM.PPT.Frontier.TallyReadout

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

open Copies

namespace Tally

open MeasureTheory
open Training (side Draws)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}
    {p : Inputs S W m q r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem adjacent (b : Boxes p) (client : FlexClient (channel S W m) W T) (bit : Bool) :
    ∃ f : Reader, Efficient f ∧
      ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ a, a < Copies.seats (m z) (q z) →
        gap S W (auxWidth S m q r) f z (pack m q z k a) =
          rate S T bit z k a - rate S T bit z k (a+1) := by
  obtain ⟨f,fast,run⟩ := compiled b client bit
  refine ⟨f,fast,?_⟩
  intro z k lo hi a le
  obtain ⟨c,eq⟩ := finSumFinEquiv.surjective (⟨a,le⟩ : Fin (Copies.seats (m z) (q z)))
  rw [← show (finSumFinEquiv c).val = a from congrArg Fin.val eq,
    gap_eq, replay_mean S T bit z k c,replay_mean S T bit z k c]
  apply congrArg₂ (· - ·)
  · refine Eq.trans ?_ (joint_avg S T bit z k c)
    refine (split_aux S m q r z _).trans ?_
    refine congrArg mean (funext fun t ↦ congrArg mean (funext fun j ↦
      congrArg mean (funext fun l ↦ congrArg mean (funext fun i ↦ ?_))))
    exact congrArg point (run z k lo hi c t j l (pairAt S z i))
  · refine Eq.trans ?_ (product_avg S T bit z k c)
    refine (split_aux S m q r z _).trans ?_
    refine congrArg mean (funext fun t ↦ congrArg mean (funext fun j ↦
      congrArg mean (funext fun l ↦ congrArg mean (funext fun i ↦
        congrArg mean (funext fun w ↦ ?_)))))
    exact congrArg point (run z k lo hi c t j l ((pairAt S z i).1,(pairAt S z w).2))

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
