module

public import Proofs.BeeKEM.Security.RetryPoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

variable {Ω : Type} [MeasurableSpace Ω] (C : Menu m q w) (k : Nat)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (B : Ω → Player P n m) (μ : Measure Ω)

def Abundant (a : Nat) : Prop :=
  ∀ b, ∀ᵐ x ∂μ, ∀ y,
    let t := Public.visible ((D.derived f).game.run (B x) k (fun _ ↦ b) (x,y))
    Game.Accept k true t → clear q k t = true → Rich C k t a

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]
    (pos : 0 < a) (rep : 0 < r) (rich : Abundant C k D f B μ a)

include rich

theorem compare_bit (b : Bool) :
    let extra := mean (fun s ↦ Residual.rate (screen (table C (Nat.mul_pos pos rep) s) k)
      D f B k μ b) - Residual.rate (clear q k) D f B k μ b
    0 ≤ extra ∧ extra ≤ delta q r := by
  let tr := fun ω : Coins Ω (Bits n) ↦
    Public.visible ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω)
  have fst : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
  refine endpoints (total C (a*r)) (law μ (uniform n)) _ _
    (Residual.measurable (clear q k) D f B k b)
    (fun s ↦ Residual.measurable (screen (table C (Nat.mul_pos pos rep) s) k) D f B k b) ?_
  exact (fst.quasiMeasurePreserving.ae (rich b)).mono fun ω h ↦ point C k pos rep tr ω (h ω.2)

theorem compare :
    |mean (fun s ↦ diff (Residual.rate (screen (table C (Nat.mul_pos pos rep) s) k)
       D f B k μ)) - diff (Residual.rate (clear q k) D f B k μ)| ≤ delta q r := by
  have lhs := compare_bit C k D f B μ pos rep rich true
  have rhs := compare_bit C k D f B μ pos rep rich false
  dsimp only at lhs rhs
  rw [mean_diff,diff,diff]
  exact abs_le.mpr ⟨by linarith [lhs.1,rhs.2],by linarith [rhs.1,lhs.2]⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
