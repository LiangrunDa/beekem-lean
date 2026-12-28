import Scratch.BeeKEMPPT.FourFaces
import Scratch.BeeKEMPPT.Research.transport.TriangularFour

namespace BeeKEM.FourFaces
open Finset Research.Transport.TriangularFour
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

theorem sum_square (f : I → ℝ) :
    (∑ i, f i)^2 ≤ (Fintype.card I : ℝ) * ∑ i, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) f

theorem total_four (M : I → I → ℝ) :
    (∑ i, ∑ j, M i j)^4 ≤ (Fintype.card I : ℝ)^4 * mixed M M := by
  let n := (Fintype.card I : ℝ)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  let G := fun i k => ∑ j, M i j * M k j
  have step : (∑ i, ∑ j, M i j)^2 ≤ n * ∑ i, ∑ k, G i k := by
    rw [sum_comm (f := M)]
    apply (sum_square _).trans
    apply le_of_eq
    congr 1
    simp only [G, sq, Fintype.sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have rest : (∑ i, ∑ k, G i k)^2 ≤ n^2 * mixed M M := by
    apply (sum_square _).trans
    rw [sq, mul_assoc, mixed]
    apply mul_le_mul_of_nonneg_left _ nn
    rw [mul_sum]
    exact sum_le_sum fun i _ => sum_square (G i)
  calc
    _ = ((∑ i, ∑ j, M i j)^2)^2 := by ring
    _ ≤ (n * ∑ i, ∑ k, G i k)^2 :=
      (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans step)).mpr step
    _ = n^2 * (∑ i, ∑ k, G i k)^2 := mul_pow _ _ _
    _ ≤ n^2 * (n^2 * mixed M M) := mul_le_mul_of_nonneg_left rest (sq_nonneg _)
    _ = _ := by dsimp [n]; ring

theorem cut_four (M : I → I → ℝ) (A : I → I → Prop) (nest : Chain A) :
    (cut A M)^4 ≤ (Fintype.card I : ℝ)^4 * (4 * mixed M M) :=
  (total_four (keep A M)).trans
    (mul_le_mul_of_nonneg_left (cut_le M A nest) (pow_nonneg (Nat.cast_nonneg _) _))

theorem cap_of_mixed (M : I → I → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hm : (Fintype.card I : ℝ)^4 * (4 * mixed M M) ≤ b^4)
    (A : I → I → Prop) (nest : Chain A) :
    cut A M ≤ b := by
  by_cases neg : cut A M ≤ 0
  · exact neg.trans hb
  exact (pow_le_pow_iff_left₀ (le_of_not_ge neg) hb (by decide : 4 ≠ 0)).mp
    ((cut_four M A nest).trans hm)

variable {X E L : Type} (hit : E → X → Bool) (H : X → ℝ)
  (C : L → X → ℝ) (w : E → ℝ) {τ η : ℝ}

theorem trace_simultaneous {Ω : Type} [Fintype Ω]
    [Fintype E] [Fintype L] (s : Finset X)
    (bd : ∀ (t : Finset X) e, value hit H t e ≤ w e) (pos : ∀ e, 0 ≤ w e)
    (ht : 0 ≤ τ) (he : 0 < η)
    (point : L → Ω → I → I → X)
    (P : L → Ω → I → E → Bool) (R : L → Ω → I → E → Bool)
    (expand : ∀ a (g : X → ℝ), (∑ x ∈ s, g x) =
      ∑ ω, ∑ i, ∑ j, g (point a ω i j))
    (factor : ∀ a ω i j e, hit e (point a ω i j) = (P a ω i e || R a ω j e))
    (b : L → Ω → ℝ) (hb : ∀ a ω, 0 ≤ b a ω)
    (limit : ∀ a ω, let M := fun i j => C a (point a ω i j)
       (Fintype.card I : ℝ)^4 * (4 * mixed M M) ≤ b a ω ^ 4) :
    ∃ q : Log E L, (q.map Prod.fst).Nodup ∧
      (∀ e, Stable hit H C w τ η (left hit q s) e) ∧
      (∑ x ∈ s, H x) ≤ (∑ x ∈ left hit q s, H x) + τ * (∑ e, w e) +
        (∑ a, ∑ ω, 2 * b a ω) / η := by
  exact simultaneous hit H C w s bd pos ht he point P R expand factor b
    (fun a ω => cap_of_mixed _ (hb a ω) (limit a ω))

end
end BeeKEM.FourFaces
