import Scratch.BeeKEMPPT.PadNoSign
import Scratch.BeeKEMPPT.PadLift

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

open Finset

section
variable {n b : ℕ}

theorem shift_shift (v w x : Tail n b) :
    shift v (shift w x) = shift (shift v w) x := by
  funext i j
  simp only [shift,add,Bool.xor_assoc]

def origin (n b : ℕ) : Tail n b := fun _ _ ↦ false

theorem shift_self (v : Tail n b) : shift v v = origin n b := by
  funext i j
  simp [shift,add,origin]

def delta (k j : Bits (width n b)) :=
  shift (blocks n b j).2 (blocks n b k).2

def select (d : Tail n b) : Bits (width n b) :=
  (blocks n b).symm ((fun _ ↦ false, origin n b),d)

theorem delta_select (d : Tail n b) : delta (select (origin n b)) (select d) = d := by
  funext i j
  simp [delta,select,origin,shift,add]

theorem uniform_delta (f : Tail n b → ℝ) (k : Bits (width n b)) :
    (𝔼 j, f (delta k j)) = 𝔼 d, f d := by
  let w := (blocks n b k).2
  let g := fun x : Block n b ↦ f (shift w x.2)
  refine (Fintype.expect_equiv (blocks n b) _ g (fun j ↦ ?_)).trans ?_
  · exact congrArg f (funext fun i ↦ ScalarTransfer.add_comm _ _)
  rw [uniform_product]
  simp only [g,Fintype.expect_const,fair]

theorem moved {P : Suite} {c : ℕ} (e : P.DK ≃ Bits b) (coin : Bits c → P.Coins)
    (H : Payload P n b) (g : Record.Decode P n b) (k j k' j' : Block n b)
    (same : shift j.2 k.2 = shift j'.2 k'.2)
    (p q : (Product.suite e coin H).PK × (Product.suite e coin H).SK)
    (t : Bits (tapeWidth H c)) :
    value (P := Product.suite e coin H) (blocks n b).symm id (read e coin H g) k j p q t =
    value (P := Product.suite e coin H) (blocks n b).symm id (read e coin H g) k' j' p q t := by
  dsimp only [value,read,Product.suite,enclose,id]
  simp only [shift_shift,same]

end

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

variable (S : Setup P bits) (W : Wire P) (H : ∀ z, Payload (P z) (copies z) (bits z))
    (A : Projection.Stages σ) (D N : ℕ → ℕ) (z : ℕ)

theorem bias_moved (ω : Word) (k j k' j' : Bits (width (copies z) (bits z)))
    (same : delta k j = delta k' j') (x : Tape (setup S H) z) (t : Coins (setup S H) z) :
    bias (setup S H) (wire S H W) (lifted bits D N copies A) z ω k j x t =
    bias (setup S H) (wire S H W) (lifted bits D N copies A) z ω k' j' x t := by
  unfold bias along
  rw [lifted_observe]
  refine expect_congr rfl fun y _ ↦ ?_
  exact moved (S.key z) (fun r ↦ ((S.coins z).run r).value) (H z)
    (Projection.read W A z (D z) (N z) (copies z) (bits z) ω)
    (blocks _ _ k) (blocks _ _ j) (blocks _ _ k') (blocks _ _ j') same _ _ t

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
