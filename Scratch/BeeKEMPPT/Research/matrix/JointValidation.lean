import Scratch.BeeKEMPPT.Research.matrix.JointRisk
import Mathlib.Tactic.Ring

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
open Finset
open scoped BigOperators

variable {D U V W H X Y I : Type}

structure Sides (D U V W H : Type) where
  left : W → U
  right : W → V
  f : D → U → H → ℝ
  g : D → V → H → ℝ

namespace Sides
variable (R : Sides D U V W H)

def first (d : D) (w : W) := R.f d (R.left w)
def second (d : D) (w : W) := R.g d (R.right w)

variable {k : ℕ} [NeZero k] (fit : D → (Fin k → W) → H)

def learned (d : D) (z : Fin k → W) := shifted (R.first d) z (fit d z)

def testL (d : D) (z : Fin k → W) (u : U) :=
  let y := R.learned fit d z
  clip (R.f d u y.1 - y.2)

def testR (d : D) (z : Fin k → W) (v : V) :=
  let y := R.learned fit d z
  clip (R.g d v y.1 + y.2)

theorem testL_range (d : D) (z : Fin k → W) (u : U) :
    R.testL fit d z u ∈ Set.Icc (-1/2) (3/2) := clip_bounds _

theorem testR_range (d : D) (z : Fin k → W) (v : V) :
    R.testR fit d z v ∈ Set.Icc (-1/2) (3/2) := clip_bounds _

variable [Fintype X] [Fintype W] [Nonempty W] [Fintype Y]
    (real : X → D × U × V) (publicData : Y → D)

def gap {B : Type} (data : X → D × B) (publicView : Y → D) (localInput : W → B)
    (test : D → (Fin k → W) → B → ℝ) : ℝ :=
  (𝔼 x, 𝔼 z, test (data x).1 z (data x).2) -
    𝔼 y, 𝔼 z, 𝔼 w, test (publicView y) z (localInput w)

def lossL := gap (fun x ↦ ((real x).1,(real x).2.1)) publicData R.left (R.testL fit)
def lossR := gap (fun x ↦ ((real x).1,(real x).2.2)) publicData R.right (R.testR fit)

def replay (x : X) (z : Fin k → W) :=
  let data := real x
  R.testL fit data.1 z data.2.1 + R.testR fit data.1 z data.2.2

def fresh (y : Y) (z : Fin k → W) (w : W) :=
  let d := publicData y
  R.testL fit d z (R.left w) + R.testR fit d z (R.right w)

theorem real_bound (q : X → ℝ) (cap : ∀ x, q x ≤ 1)
    (joint : ∀ x h, q x ≤ R.f (real x).1 (real x).2.1 h + R.g (real x).1 (real x).2.2 h) :
    (𝔼 x, q x) ≤ 𝔼 x, 𝔼 z, R.replay fit real x z := by
  refine expect_le_expect fun x _ ↦ le_expect univ_nonempty fun z _ ↦ ?_
  exact validate (cap x) (joint x (R.learned fit (real x).1 z).1) (R.learned fit (real x).1 z).2

omit [Nonempty W] in
theorem losses :
    (𝔼 x, 𝔼 z, R.replay fit real x z) = (𝔼 y, 𝔼 z, 𝔼 w, R.fresh fit publicData y z w) +
      R.lossL fit real publicData + R.lossR fit real publicData := by
  simp only [replay, fresh, expect_add_distrib, lossL, lossR, gap]
  ring

variable [Fintype I] [Nonempty I] (menu : D → I → H × ℝ)

def population := 𝔼 y, risk (R.first (publicData y)) (R.second (publicData y))

def complexity (k : ℕ) [NeZero k] :=
  𝔼 y, 𝔼 z : Fin k → W,
    penalty (R.first (publicData y)) (R.second (publicData y)) (menu (publicData y)) z

def Generalizes : Prop :=
  ∀ y, Controls (R.first (publicData y)) (R.second (publicData y)) (menu (publicData y))

def AllPairs : Prop := ∀ y, Cross (R.first (publicData y)) (R.second (publicData y))

def Optimal : Prop :=
  ∀ y, Fits (R.first (publicData y)) (R.second (publicData y)) (fit (publicData y))

theorem fair_bound [Nonempty H] (pairs : R.AllPairs publicData)
    (best : R.Optimal fit publicData) (all : R.Generalizes publicData menu) :
    (𝔼 y, 𝔼 z, 𝔼 w, R.fresh fit publicData y z w) ≤
    R.population publicData + R.complexity publicData menu k := by
  rw [population, complexity, ← expect_add_distrib]
  refine expect_le_expect fun y _ ↦ ?_
  exact conditional_bound _ _ _ _ (pairs y) (best y) (all y)

theorem combined [Nonempty H] (q : X → ℝ) (cap : ∀ x, q x ≤ 1)
    (joint : ∀ x h, q x ≤ R.f (real x).1 (real x).2.1 h + R.g (real x).1 (real x).2.2 h)
    (pairs : R.AllPairs publicData) (best : R.Optimal fit publicData)
    (all : R.Generalizes publicData menu) :
    (𝔼 x, q x) ≤ R.population publicData + R.complexity publicData menu k +
      R.lossL fit real publicData + R.lossR fit real publicData := by
  refine (R.real_bound fit real q cap joint).trans ?_
  rw [R.losses fit real publicData]
  exact add_le_add (add_le_add (R.fair_bound fit publicData menu pairs best all) le_rfl) le_rfl

end Sides
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint
