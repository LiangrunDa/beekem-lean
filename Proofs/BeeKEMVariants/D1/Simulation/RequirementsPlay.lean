module

public import Proofs.BeeKEMVariants.D1.Simulation.RequirementsSource
public import Proofs.BeeKEMVariants.D1.Security

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Requirements

open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier BeeKEMVariants.Dynamic.Embedding
open scoped ENNReal

attribute [local instance] Play.Tape.space

variable {P : ℕ → Suite} {n L m q r : ℕ → ℕ} {S : Setup P n} {W : Wire P}
    {A : ℕ → Type}

def Conforms (p : Inputs S W m q r) (C : D1Port.Family P n m r A) : Prop :=
  ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ z k, 1 ≤ k →
    let g := D1.game p z
    let a := D1.player (q := q) C z
    ENNReal.ofReal (g.ki (D1.law p z) a k) ≤ ε z ∧
      ENNReal.ofReal (g.advantage (D1.law p z) a k - 1/2) ≤ ε z ∧
      ∀ w o, (g.run a k w o).autoWin = false

theorem conforms (p : Inputs S W m q r) (C : D1Port.Family P n m r A)
    (small : UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (Stage.deploy C q z k)|)) :
    Conforms p C := by
  obtain ⟨ε,negl,bound⟩ := small
  refine ⟨ε,negl,?_⟩
  intro z k pos
  have h := bound z k pos
  dsimp only
  refine ⟨?_,?_,D1.dependable p C z k⟩
  · exact le_trans (le_of_eq (congrArg ENNReal.ofReal (D1.ki_eq p C z k))) h
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  have adv := D1.score_le p C z k
  rw [D1.ki_eq] at adv
  exact sub_le_iff_le_add'.mpr (adv.trans (add_le_add le_rfl
    (half_le_self (abs_nonneg (delta S z (Stage.deploy C q z k))))))

theorem Source.arena (d : Source L n) (hm : Source.Fast m) (hq : Source.Fast q)
    (hr : Source.Fast r) (secure : WordHKR L n d.gen d.derive)
    (scan : Scanners (d.inputs hm hq hr)) {C : D1Port.Family d.suite n m r A}
    (ok : D1Port.Uniform d.setup d.wire m q r C) :
    Conforms (d.inputs hm hq hr) C :=
  conforms _ C (d.guarantee hm hq hr secure scan ok)

end BeeKEMVariants.Dynamic.Requirements
end
