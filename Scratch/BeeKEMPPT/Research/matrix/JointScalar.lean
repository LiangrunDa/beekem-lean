import Scratch.BeeKEMPPT.Research.matrix.JointSource

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
open IdealSecret PPT PPT.Frontier Finset Record
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Rectangle (sign)
open scoped BigOperators
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 540000

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P)
    (Z : Test → Bool) (d : ℕ → ℕ) (z : ℕ) (n : ℕ) [NeZero n]

abbrev tapes := Draw n (d z) (bits z) (S.pairs z).length (S.coins z).length
abbrev trainTape := Training (bits z) (S.pairs z).length (S.coins z).length
abbrev draw := fun t ↦ ((S.pairs z).run t).value
abbrev drawCoin := fun t ↦ ((S.coins z).run t).value
abbrev inputs : tapes S d z n → Data (P z) n (d z) :=
  actual (S.key z) (draw S z) (drawCoin S z)
abbrev publicPart : PublicTape n (d z) (bits z) (S.pairs z).length → Common (P z) n (d z) :=
  fair (S.key z) (draw S z)
abbrev read : Bits (d z) → Observe (P z) := fun ω ↦ observe S W Z z (List.ofFn ω)
abbrev contribution (s : Bool) (x : tapes S d z n) :=
  sign s * score (read S W Z d z) (inputs S d z n x)

theorem value (s : Bool) :
    (𝔼 x, contribution S W Z d z n s x) = sign s * mean S W Z d z := by
  unfold contribution
  rw [← mul_expect]
  exact congrArg (sign s * ·) (score_law (S.key z) (draw S z) (drawCoin S z) (read S W Z d z) n)

theorem bounded_contribution (s : Bool) (x : tapes S d z n) :
    contribution S W Z d z n s x ≤ 1 := by
  refine score_cap n _ ?_ _ s
  intros
  unfold read observe
  split <;> simp

variable {A H I : Type} [Nonempty H] [Fintype I] [Nonempty I]
    (G : Support (P z) n (d z) A H)

abbrev graph := G.sides (S.key z) (draw S z) (drawCoin S z)

def RealWitness (s : Bool) : Prop :=
  ∀ x : tapes S d z n, G.Allows (inputs S d z n x) (contribution S W Z d z n s x)

variable (menu : Common (P z) n (d z) → I → H × ℝ)

local notation "R" => graph S d z n G
local notation "B" => publicPart S d z n
local notation "X" => inputs S d z n

theorem scalar_bound (s : Bool) (real : RealWitness S W Z d z n G s)
    (cross : G.CrossWitness (S.key z) (draw S z) (drawCoin S z))
    (all : (R).Generalizes B menu)
    (k : ℕ) [NeZero k] (fit : Common (P z) n (d z) → (Fin k → trainTape S z) → H)
    (best : (R).Optimal fit B) :
    sign s * mean S W Z d z ≤
    (R).population B + (R).complexity B menu k + (R).lossL fit X B + (R).lossR fit X B := by
  rw [← value S W Z d z n]
  refine (R).combined fit X B menu (contribution S W Z d z n s)
    (bounded_contribution S W Z d z n s) ?_ (G.pairs _ _ _ cross) best all
  intro x h
  exact G.upper _ (real x) h

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
