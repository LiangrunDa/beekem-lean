import Scratch.BeeKEMPPT.PadAligned
noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

theorem atKeys_lift (S : Setup P bits) (W : Wire P) (z : ℕ)
    (room : ∀ x (t : Record.Machine.Tape S z (D z) (N z)),
      2 * (Record.Machine.write S W z
        (row (Record.Machine.source S z (D z) (N z) t) x)).length + 1 ≤ copies z)
    (hd : 0 < N z → 0 < D z) (A : Projection.Stages σ) (ω : Word)
    (k j : Bits (width (copies z) (bits z)))
    (eq : (blocks (copies z) (bits z) k).2 = (blocks (copies z) (bits z) j).2) :
    let H := Record.Machine.bundle S W D N copies
    atKeys (setup S H) (wire S H W) (lifted bits D N copies A) z ω k j =
      Projection.gap S W D N A z ω hd := by
  dsimp only [atKeys]
  rw [lifted_observe]
  let pair := fun t ↦ ((S.pairs z).run t).value
  let coin := fun t ↦ ((S.coins z).run t).value
  let write : Packet (P z) (D z) (N z) → Tail (copies z) (bits z) :=
    Projection.write S W z (copies z)
  let g := Projection.read W A z (D z) (N z) (copies z) (bits z) ω
  exact (packed (S.K z) (S.key z) pair coin (Record.payload pair coin write) g
    (S.pointwise z) _ _ eq).trans
    (Record.packed_mean (S.K z) (S.key z) pair coin write
      (Projection.model S W A z (D z) (N z) ω hd) g (S.pointwise z)
      (fun _ _ ↦ Projection.good S W A z ω hd pair coin room _ _))

theorem together_lift (S : Setup P bits) (W : Wire P) (z : ℕ)
    (room : ∀ x (t : Record.Machine.Tape S z (D z) (N z)),
      2 * (Record.Machine.write S W z
        (row (Record.Machine.source S z (D z) (N z) t) x)).length + 1 ≤ copies z)
    (hd : 0 < N z → 0 < D z) (A : Projection.Stages σ) (u : ℕ → ℕ) :
    let H := Record.Machine.bundle S W D N copies
    together (setup S H) (wire S H W) (lifted bits D N copies A) u z =
      Projection.mean S W D N A u z hd := by
  unfold together Projection.mean
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  refine Eq.trans ?_ (Fintype.expect_const (ι := Bits (width (copies z) (bits z))) _)
  exact Finset.expect_congr rfl fun k _ ↦ atKeys_lift S W z room hd A _ k k rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
