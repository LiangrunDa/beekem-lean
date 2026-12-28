import Scratch.BeeKEMPPT.Research.matrix.KeyTime
import Scratch.BeeKEMPPT.Research.matrix.RecordProgram
import Scratch.BeeKEMPPT.Research.global.ScalarInputs

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits m q r D N : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem qualify (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W D N copies
      let prog := Record.Machine.program p hD hN hn
      let p' := inputs p prog hn
      ∃ _box : Boxes p',
        (∀ z x (t : Record.Machine.Tape S z (D z) (N z)),
          2 * (Record.Machine.write S W z
            (row (Record.Machine.source S z (D z) (N z) t) x)).length + 1 ≤ copies z) ∧
        HKR (setup S H) (wire S H W) ∧
        SingleCPA (setup S H) (wire S H W) ∧
        Negligible (setup S H).honestError := by
  obtain ⟨copies,hn,room⟩ := Record.Machine.choose p hD hN
  let H := Record.Machine.bundle S W D N copies
  let prog := Record.Machine.program p hD hN hn
  exact ⟨copies,hn,boxes p prog hn,room,KeyLaw.product_hkr H p hn hk,
    Slice.singleCPA H p se hn,honestError S H (PPT.Frontier.bounded hn) err⟩

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
