import Scratch.BeeKEMPPT.Research.matrix.PoolOdd

noncomputable section
namespace Proofs.BeeKEM.Security.Pool
open Matrix Finset
open scoped Matrix BigOperators

variable {I J Ω : Type*} [DecidableEq I] [DecidableEq J] [Fintype Ω] [Fintype J]
    (π : Ω → Draw I J) (g : Ω → ℝ)

def Across (ε : ℝ) (a b : Cell I J) : Prop :=
  ∃ l r : Ω → ℝ, (∀ w, g w = l w + r w) ∧
    SingleCal π (fun w ↦ l w * S (π w) b) ε a ∧
    SingleCal π (fun w ↦ r w * S (π w) a) ε b

theorem Across.left {ε : ℝ} (he : 0 ≤ ε) (a b : Cell I J)
    (hc : SingleCal π (fun w ↦ g w * S (π w) b) ε a) : Across π g ε a b := by
  exact ⟨g,fun _ ↦ 0,fun _ ↦ (add_zero _).symm,hc,
    fun _ _ ↦ by simpa using he⟩

theorem Across.right {ε : ℝ} (he : 0 ≤ ε) (a b : Cell I J)
    (hc : SingleCal π (fun w ↦ g w * S (π w) a) ε b) : Across π g ε a b := by
  exact ⟨fun _ ↦ 0,g,fun _ ↦ (zero_add _).symm,fun _ _ ↦ by simpa using he,hc⟩

variable [Fintype I]

theorem Across.bound {ε : ℝ} (he : 0 ≤ ε) {a b : Cell I J}
    (h : Across π g ε a b) : |𝔼 w, g w * (S (π w) a * S (π w) b)| ≤ 2*ε := by
  obtain ⟨l,r,eq,hl,hr⟩ := h
  have k := (abs_add_le _ _).trans (add_le_add (single π _ he _ hl) (single π _ he _ hr))
  rw [← expect_add_distrib, ← two_mul] at k
  refine le_trans (le_of_eq (congrArg abs (expect_congr rfl fun w _ ↦ ?_))) k
  rw [eq]
  ring

variable (P : Ω → Operator I J) (e : Operator I J)

structure Calibrated : Prop where
  diagonal : ∀ a, SingleCal π (fun w ↦ g w * P w a a) (e a a) a
  inside : ∀ i u v r t, u ≠ r → v ≠ t →
    TwoCal π (fun w ↦ g w * P w (i,u,v) (i,r,t)) (e (i,u,v) (i,r,t)) i u v r t
  different : ∀ a b, a.1 ≠ b.1 → Across π (fun w ↦ g w * P w a b) (e a b) a b

private theorem impossible (a b : Cell I J) (hh : ∀ p : Draw I J, B p a * B p b = 0) :
    ∀ p : Draw I J, B p a * B p b - pair a b = 0 := by
  intro p
  simp [pair,hh]

theorem local_bound (hc : Calibrated π g P e) (a b : Cell I J) (he : 0 ≤ e a b) :
    |𝔼 w, g w * P w a b * residual (π w) a b| ≤ 2*e a b := by
  obtain ⟨i,u,v⟩ := a
  obtain ⟨j,r,t⟩ := b
  by_cases hij : i = j
  · subst j
    simp only [residual,↓reduceIte]
    by_cases hu : u = r
    · subst r
      by_cases hv : v = t
      · subst t
        have sq (w : Ω) : B (π w) (i,u,v) * B (π w) (i,u,v) = B (π w) (i,u,v) := by
          simp [B]
        simp only [sq,common,↓reduceIte,one_mul]
        exact (single π _ he _ (hc.diagonal (i,u,v))).trans (by linarith)
      · have hz (p : Draw I J) : B p (i,u,v) * B p (i,u,t) = 0 := by
          by_cases hp : p i u = v
          · simp [B,hp,hv]
          · simp [B,hp]
        simp [impossible _ _ hz]
        exact he
    · by_cases hv : v = t
      · subst t
        have hz (p : Draw I J) : B p (i,u,v) * B p (i,r,v) = 0 := by
          by_cases hp : p i r = v
          · subst v
            simp [B,hu]
          · simp [B,hp]
        simp [impossible _ _ hz]
        exact he
      · exact joint π _ he i u v r t hu (hc.inside i u v r t hu hv)
  · simp only [residual,hij,↓reduceIte]
    exact Across.bound π _ he (hc.different _ _ hij)

theorem weighted (hm : 2 ≤ Fintype.card J) (hs : ∀ w, Supported (P w))
    (hc : Calibrated π g P e) (he : ∀ a b, 0 ≤ e a b) :
    |𝔼 w, g w * (B (π w) ⬝ᵥ (P w *ᵥ B (π w)) -
      (P w).trace / ((Fintype.card J : ℝ)-1))| ≤ ∑ a, ∑ b, 2*e a b := by
  simp only [centered hm (hs _),mul_sum,← mul_assoc,expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ local_bound π g P e hc a b (he a b))

end Proofs.BeeKEM.Security.Pool
