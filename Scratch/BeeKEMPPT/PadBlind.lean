import Scratch.BeeKEMPPT.PadTraceLaw

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

open Finset
section
variable {P : Suite} {n b c : ℕ}

/-- The projected test can only access its input through one translated tail. -/
theorem payload_value (e : P.DK ≃ Bits b) (coin : Bits c → P.Coins)
    (H : Payload P n b) (g : Record.Decode P n b) (k j : Block n b)
    (p q : (Product.suite e coin H).PK × (Product.suite e coin H).SK)
    (t : Bits (tapeWidth H c)) :
    let h := H.write (row (H.seed (coinTapes H c t).2) (p.2 none))
    let d := shift (shift j.2 k.2) h
    value (P := Product.suite e coin H) (blocks n b).symm id (read e coin H g) k j p q t =
      Record.contrast (e (P.share (q.1 none) (p.2 none))) (g (q.1 none) (p.1 none) d) := by
  dsimp only [value,read,Product.suite,enclose,id,Record.contrast]
  rw [shift_shift]
  refine congrArg (_ - ·) ?_
  refine (Fintype.expect_equiv (blocks n b) _
    (fun v ↦ g (q.1 none) (p.1 none)
      (shift (shift j.2 k.2) (H.write (row (H.seed (coinTapes H c t).2) (p.2 none))))
      v.1.1) (fun _ ↦ rfl)).trans ?_
  exact head_first _ _

theorem shifted_mean (h : Tail n b) (f : Tail n b → ℝ) (k : Bits (width n b)) :
    (𝔼 j, f (shift (delta k j) h)) = 𝔼 d, f d := by
  refine (uniform_delta (fun d ↦ f (shift d h)) k).trans ?_
  refine Eq.trans ?_ (fair h f)
  exact expect_congr rfl fun d _ ↦ congrArg f (funext fun i ↦ ScalarTransfer.add_comm _ _)

end

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

variable (S : Setup P bits) (W : Wire P) (H : ∀ z, Payload (P z) (copies z) (bits z))
    (A : Projection.Stages σ) (D N u : ℕ → ℕ) (z : ℕ)

def base (n : ℕ) (ω : Word) (x : Tape S z) (d : Tail n (bits z)) :=
  𝔼 y : Tape S z,
    Record.contrast ((S.key z) ((P z).share (pair S z y).1 (pair S z x).2))
      (Projection.read W A z (D z) (N z) n (bits z) ω (pair S z y).1 (pair S z x).1 d)

def first (x : Tape (setup S H) z) :=
  tapes (copies z) (S.pairs z).length x none

def payloadAt (x : Tape (setup S H) z) (t : Coins (setup S H) z) :=
  let h := H z
  let seed := (coinTapes h (S.coins z).length t).2
  h.write (row (h.seed seed) (pair S z (first S H z x)).2)

theorem bias_payload (ω : Word) (k j : Bits (width (copies z) (bits z)))
    (x : Tape (setup S H) z) (t : Coins (setup S H) z) :
    bias (setup S H) (wire S H W) (lifted bits D N copies A) z ω k j x t =
      base S W A D N z (copies z) ω (first S H z x)
        (shift (delta k j) (payloadAt S H z x t)) := by
  let d := shift (delta k j) (payloadAt S H z x t)
  let f := fun y : Tape S z ↦
    Record.contrast ((S.key z) ((P z).share (pair S z y).1 (pair S z (first S H z x)).2))
      (Projection.read W A z (D z) (N z) (copies z) (bits z) ω
        (pair S z y).1 (pair S z (first S H z x)).1 d)
  refine Eq.trans ?_ (Record.first_mean (copies z) (S.pairs z).length f)
  unfold bias along
  rw [lifted_observe]
  refine expect_congr rfl fun y _ ↦ ?_
  exact payload_value (S.key z) (fun l ↦ ((S.coins z).run l).value) (H z)
    (Projection.read W A z (D z) (N z) (copies z) (bits z) ω)
    (blocks _ _ k) (blocks _ _ j) _ _ t

theorem blind (ω : Word) (k : Bits (width (copies z) (bits z)))
    (x : Tape (setup S H) z) (t : Coins (setup S H) z) (f : ℝ → ℝ) :
    (𝔼 j, f (bias (setup S H) (wire S H W) (lifted bits D N copies A) z ω k j x t)) =
    𝔼 d, f (base S W A D N z (copies z) ω (first S H z x) d) := by
  simp_rw [bias_payload]
  exact shifted_mean _ (fun d ↦ f (base S W A D N z (copies z) ω (first S H z x) d)) k

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
