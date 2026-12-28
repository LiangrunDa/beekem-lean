import Scratch.BeeKEMPPT.CrossScore
import Scratch.BeeKEMPPT.ExactRow

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal ENNReal
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Levels.Family

namespace CrossWindow

open JointRows JointRows.Bee JointRows.Bee.CrossView

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem program (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let pp := inputs p (Record.Machine.program p p.size.height
        (TrialTape.count_time p p.size.height) hn) hn
      ∃ d : JointRows.Reader, Fast d ∧
        (∀ z, (Gauge.span q z : ℝ)^2 * Kernel.realDiff pp d z =
          Gauge.energy q (totalFlex hh S T) z) ∧
        (Cslib.Crypto.Negligible (fun z => ‖Kernel.realDiff pp d z‖₊) ↔ FlexSecure hh S T) ∧
        ∀ (k : Probe), Timely k → ∀ B : ℕ → ℕ, PolynomiallyBounded B →
        ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
          ∀ (z : ℕ) (J : Type) [Fintype J] (φ : Detail → J → JointRows.W → ℝ) (c : Detail → J → ℝ),
          (∀ x ∈ (rows4 pp z).support,
            PairKernel.Represents (reveal pp) k (ready4 pp) (z,visible pp z x) (φ x)) →
          PairKernel.mean (rows4 pp) (finite4 pp) z (fun x ↦ ∑ i, c x i ^ 2) ≤ B z →
          ∀ w : ℕ, 1 ≤ w →
            totalFlex hh S T z w ^ 2 ≤ (Gauge.span q z : ℝ)^3 *
              (CrossView.residual pp d z (fun x y ↦ ∑ i, c x i * φ x i y) + ε z) := by
  intro T
  obtain ⟨n,hn,_,Z,u,hZ,hu,hk',se',_,_,_,_,law,equiv⟩ :=
    exact_program p hk se err hh room a
  let H := Record.Machine.bundle S W (Varying.height q) (poolSize m q) n
  let pp := inputs p (Record.Machine.program p p.size.height
    (TrialTape.count_time p p.size.height) hn) hn
  let d := ScalarBridge.reader Z u
  have eq : Kernel.realDiff pp d = mean (setup S H) (wire S H W) Z u :=
    funext (ScalarBridge.signed pp Z u)
  refine ⟨n,hn,d,ScalarBridge.fast Z u hZ hu,?_,?_,?_⟩
  · rw [eq]
    exact law
  · rw [eq]
    exact equiv
  intro k fast B hb
  obtain ⟨ε,small,bound⟩ := CrossView.bound pp hk' se' k fast hb
  refine ⟨ε,small,?_⟩
  intro z J _ φ c hf hc w pos
  have money := (abs_le.mp (bound d z J φ c hf hc)).2
  have : ∀ z, Countable (P z).SK := fun z => (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z => (S.key z).injective.countable
  rw [Disclosure.flex_capped hh S T z w]
  refine (Gauge.square_le (q := q) (totalFlex hh S T) z (clipped q z w)
    (clipped_pos q z pos) (clipped_le q z w)).trans ?_
  rw [← law z,← eq,← mul_assoc]
  have factor : (Gauge.span q z : ℝ) * (Gauge.span q z : ℝ)^2 =
      (Gauge.span q z : ℝ)^3 := by ring
  rw [factor]
  exact mul_le_mul_of_nonneg_left (by linarith only [money]) (by positivity)

end CrossWindow
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
