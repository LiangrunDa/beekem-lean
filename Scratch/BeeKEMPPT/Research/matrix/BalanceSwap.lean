import Scratch.BeeKEMPPT.Research.matrix.BalanceSigns
import Scratch.BeeKEMPPT.Research.matrix.JointSymmetry

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset Real
open scoped BigOperators
open Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Symmetry (Double twice)
open Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Symmetry renaming flip → exchange
open _root_.BeeKEM.Research.FreshProbability (signed)

variable {n : ℕ} {Ω R : Type} [Fintype R] {D : ℝ}
    (z : Fin n → Ω → R → ℝ) (pick : (Fin n → Ω) → R → ℝ)

def score (D : ℝ) (x : Fin n → Ω) (v : R → ℝ) :=
  ∑ i, clip D (z i (x i) ⬝ᵥ v)

def excess (D : ℝ) (p : Double Ω n) :=
  score z D p.1 (pick p.1) - score z D p.2 (pick p.1)

theorem per_pair [NeZero n] (hD : 1 ≤ D) (p : Double Ω n) :
    (𝔼 s, excess z pick D (exchange s p)) ≤ 2*D*penalty (Fin n) R := by
  let a := fun j : Fin n × Bool ↦ z j.1 (if j.2 then p.1 j.1 else p.2 j.1)
  let v := fun s ↦ pick (exchange s p).1
  refine le_trans (le_of_eq ?_) (clipped_bound a v hD)
  change _ = 𝔼 s, signed (fun i ↦ clip D (a (i,true) ⬝ᵥ v s) -
    clip D (a (i,false) ⬝ᵥ v s)) s
  refine expect_congr rfl fun s _ ↦ ?_
  rw [excess,score,score,← sum_sub_distrib,signed]
  refine sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> simp [a,v,exchange,hs]

variable [Fintype Ω] [Nonempty Ω]

def Controlled (D : ℝ) : Prop :=
  ∀ i v, (𝔼 w, clip D (z i w ⬝ᵥ v)) ≤ 0

theorem second (hc : Controlled z D) (v : R → ℝ) : (𝔼 x, score z D x v) ≤ 0 := by
  rw [show (fun x ↦ score z D x v) = (fun x ↦ ∑ i, clip D (z i (x i) ⬝ᵥ v)) from rfl,
    expect_sum_comm]
  refine sum_nonpos fun i _ ↦ ?_
  refine le_trans (le_of_eq ?_) (hc i v)
  refine (Fintype.expect_equiv (Equiv.funSplitAt i Ω) _ (fun p ↦
    clip D (z i p.1 ⬝ᵥ v)) (fun _ ↦ rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

theorem price_bound [NeZero n] (hD : 1 ≤ D) (hc : Controlled z D) :
    (𝔼 x, ∑ i, min 1 (z i (x i) ⬝ᵥ pick x)) ≤ 2*D*penalty (Fin n) R := by
  have direct : (𝔼 x, ∑ i, min 1 (z i (x i) ⬝ᵥ pick x)) ≤
      𝔼 p, excess z pick D p := by
    rw [← univ_product_univ, expect_product]
    refine expect_le_expect fun x _ ↦ ?_
    simp only [excess, expect_sub_distrib, Fintype.expect_const]
    refine le_trans (b := score z D x (pick x)) (sum_le_sum (fun _ _ ↦ le_max_right _ _)) ?_
    linarith [second z hc (pick x)]
  have eq (s : Fin n → Bool) :
      (𝔼 p, excess z pick D (exchange s p)) = 𝔼 p, excess z pick D p :=
    Fintype.expect_equiv (⟨exchange s,exchange s,twice s,twice s⟩ : Equiv.Perm (Double Ω n)) _ _
      (fun _ ↦ rfl)
  have h := expect_le (univ_nonempty (α := Double Ω n)) (fun p _ ↦ per_pair z pick hD p)
  rw [expect_comm] at h
  simp only [eq,Fintype.expect_const] at h
  exact direct.trans h

theorem modes_control {J : Fin n → Type} [∀ i, Fintype (J i)]
    (M : ∀ i, Modes Ω (J i)) (b : ∀ i, R → J i → ℝ)
    (hz : ∀ i w j, z i w j = (M i).sum (b i j) w)
    (hD : 1 ≤ D) (size : ∀ i, (Fintype.card (J i) : ℝ) ≤ D) : Controlled z D := by
  intro i v
  let a := fun l ↦ ∑ j, b i j l * v j
  have eq (w : Ω) : z i w ⬝ᵥ v = (M i).sum a w := by
    simp only [dotProduct, hz, Modes.sum, a, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _
  simp_rw [eq]
  exact (M i).clipped hD (size i) a

end Proofs.BeeKEM.Security.Balance
