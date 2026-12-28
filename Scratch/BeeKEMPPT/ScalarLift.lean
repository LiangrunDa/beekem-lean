import Scratch.BeeKEMPPT.Research.global.ScalarTest
import Scratch.BeeKEMPPT.Research.global.ScalarRate

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

def raw (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (z : ℕ) (ω : Word) : ℝ :=
  Record.oneMean (S.key z) (fun t => ((S.pairs z).run t).value)
    (fun t => ((S.coins z).run t).value) (observe S W Z z ω)

def mean (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (r : ℕ → ℕ) (z : ℕ) : ℝ :=
  𝔼 u : Bits (r z), raw S W Z z (List.ofFn u)

theorem raw_lift (S : Setup P bits) (W : Wire P) (C : PPT.Local)
    (ok : ShareCorrect (setup S (Record.Machine.bundle S W D N copies))
      (wire S (Record.Machine.bundle S W D N copies) W) C)
    (z : ℕ) (room : ∀ x (t : Record.Machine.Tape S z (D z) (N z)),
      2 * (Record.Machine.write S W z
        (row (Record.Machine.source S z (D z) (N z) t) x)).length + 1 ≤ copies z)
    (hd : 0 < N z → 0 < D z) (A : Projection.Stages σ) (ω : Word) :
    let H := Record.Machine.bundle S W D N copies
    raw (setup S H) (wire S H W) (lifted C bits D N copies A) z ω =
      Projection.gap S W D N A z ω hd := by
  dsimp only [raw]
  rw [lifted_observe ok A D N z ω]
  let pair := fun t => ((S.pairs z).run t).value
  let coin := fun t => ((S.coins z).run t).value
  let write : Packet (P z) (D z) (N z) → Tail (copies z) (bits z) :=
    Projection.write S W z (copies z)
  exact Record.packed_mean (S.K z) (S.key z) pair coin write
    (Projection.model S W A z (D z) (N z) ω hd)
    (Projection.read W A z (D z) (N z) (copies z) (bits z) ω) (S.pointwise z)
    (fun _ _ => Projection.good S W A z ω hd pair coin room _ _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem realize (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) (hd : ∀ z, 0 < N z → 0 < D z)
    (hA : Projection.Time s A) :
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W D N copies
      let S' := setup S H
      let W' := wire S H W
      let pp := inputs p (Record.Machine.program p hD hN hn) hn
      ∃ (_ : Boxes pp) (Z : Test → Bool), Time Z ∧ HKR S' W' ∧ SingleCPA S' W' ∧
        Negligible S'.honestError ∧
        (∀ z ω, raw S' W' Z z ω = Projection.gap S W D N A z ω (hd z)) ∧
        (∀ g z, mean S' W' Z g z = Projection.mean S W D N A g z (hd z)) := by
  obtain ⟨n,hn,box,room,hk',se',err'⟩ := qualify p hk se err hD hN
  let H := Record.Machine.bundle S W D N n
  let pp := inputs p (Record.Machine.program p hD hN hn) hn
  let Z := lifted pp.program bits D N n A
  have ht : Time Z := lifted_time pp.good.time p.size.secret hD hN hn hA
  have e (z : ℕ) (ω : Word) : raw (setup S H) (wire S H W) Z z ω =
      Projection.gap S W D N A z ω (hd z) :=
    raw_lift S W pp.program pp.good.share z (room z) (hd z) A ω
  refine ⟨n,hn,box,Z,ht,hk',se',err',e,?_⟩
  intro g z
  exact Finset.expect_congr rfl fun i _ => e z (List.ofFn i)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
