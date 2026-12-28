import Scratch.BeeKEMPPT.Research.matrix.OriginalReplay

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide MeasureTheory SingleChallenge Batch.Path Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators
set_option synthInstance.maxSize 1024

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (hh : ∀ z, 0 < h z) (T : Phase.Private.Tagged P bits m q σ r) (z k : ℕ)

theorem total_program (room : Nat.clog 2 (q z+2) < h z) :
    Phase.Private.totalFlex hh S T z k =
    𝔼 a, ∑ i : Wide.Slot (q z), 𝔼 w, 𝔼 g, 𝔼 p,
      selected (S.key z) (pair S z) (coin S z)
        (program S z (hh z) (localActor T z a) k i w)
        (pair S z g).1 (pair S z p).1 (pair S z p).2 :=
  total_replay S hh T z k (fun a i ↦ program S z (hh z) (localActor T z a) k i)
    (fun a i w ↦ replay S z (hh z) (localActor T z a) k i w
      (Select.Meter.Actor.select_queries _) room)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
