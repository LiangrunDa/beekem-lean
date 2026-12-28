module

public import Proofs.BeeKEMVariants.D1.Play.Joint
public import Proofs.BeeKEMVariants.D1.Scan.Uniform

@[expose] public section

noncomputable section

namespace BeeKEMVariants.D1
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier
open BeeKEMVariants.Dynamic
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) {A : ℕ → Type} (C : D1Port.Family P bits m r A)
    (z k : ℕ)

attribute [local instance] Play.Tape.space

def game := Play.arena p z (Stage.anchorAt m z) (D1Bounds.Q q z) (Bits (r z))

def law (_ : Inputs S W m q r) (z : ℕ) :=
  Play.Tape.law (Bits (r z)) (Fin (D1Bounds.Q q z) → Bits (bits z))
    (Embedding.Draws S z (D1Bounds.B q m z))

def player := Play.adapt z (D1Bounds.Q q z) (C z)

theorem dependable (w : ℕ → Bool) (o) :
    ((game p z).run (player (q := q) C z) k w o).autoWin = false :=
  Play.safe p z (Stage.anchorAt m z) (D1Bounds.Q q z) (C z) k w o

theorem ki_eq :
    (game p z).ki (law p z) (player (q := q) C z) k =
      |Embedding.delta S z (Stage.deploy C q z k)| :=
  Play.joint p z (Stage.anchorAt m z) (D1Bounds.Q q z) (C z) k

theorem score_le :
    (game p z).advantage (law p z) (player (q := q) C z) k ≤
      1/2 + (game p z).ki (law p z) (player (q := q) C z) k / 2 := by
  rw [ki_eq]
  exact Play.winning p z (Stage.anchorAt m z) (D1Bounds.Q q z) (C z) k

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem indistinguishable (h : HKR S W) (ok : D1Port.Uniform S W m q r C) :
    UniformSmall (fun z k ↦ ENNReal.ofReal ((game p z).ki (law p z) (player (q := q) C z) k)) := by
  exact (Embedding.Sensor.Entry.uniform p h ok).mono fun z k _ ↦
    le_of_eq (congrArg ENNReal.ofReal (ki_eq p C z k))

theorem security (h : HKR S W) (ok : D1Port.Uniform S W m q r C) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal ((game p z).ki (law p z) (player (q := q) C z) k) ≤ ε z ∧
      ENNReal.ofReal ((game p z).advantage (law p z) (player (q := q) C z) k - 1/2) ≤ ε z ∧
      ∀ w o, ((game p z).run (player (q := q) C z) k w o).autoWin = false := by
  obtain ⟨ε,small,le⟩ := indistinguishable p C h ok
  refine ⟨ε,small,fun z k hk ↦ ⟨le z k hk,?_,dependable p C z k⟩⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le z k hk)
  have pos := (game p z).ki_nonneg (μ := law p z) (A := player (q := q) C z) (κ := k)
  have scalar (x y : ℝ) (bound : x ≤ 1/2 + y/2) (nonneg : 0 ≤ y) : x - 1/2 ≤ y := by
    linarith
  exact scalar _ _ (score_le p C z k) pos

end BeeKEMVariants.D1
