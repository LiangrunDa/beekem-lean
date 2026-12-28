module

public import Scratch.BeeKEMPPT.Research.fresh_machine.RegisterPaths

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {n : ℕ}

def remaining (g : Gate n) (k : ℕ) := layer (entropy g) k

theorem remaining_nonneg (g : Gate n) (k : ℕ) : 0 ≤ remaining g k :=
  layer_nn _ _ (entropy_nn g)

theorem remaining_gain (g : Gate n) (i : ℕ) :
    remaining g (i+1) = remaining g i - gain g i := by
  unfold remaining gain drop
  ring

theorem remaining_mono (g : Gate n) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) :
    remaining g j ≤ remaining g i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [remaining_gain]
    exact (sub_le_self _ (gain_nn _ hj)).trans (ih (by omega))

theorem remaining_bound (R : ℕ → Gate n) (c : ℕ → ℝ)
    (h : ∀ i < n, remaining (R (i+1)) (i+1) ≤ remaining (R i) (i+1) + c i) :
    (∑ i ∈ range n, gain (R i) i) ≤ entropy (R 0) [] + ∑ i ∈ range n, c i := by
  refine cumulative (fun i ↦ remaining (R i) i) _ _ _ (remaining_nonneg _ _) ?_
  intro i hi
  have a := h i hi
  rw [remaining_gain (R i)] at a
  linarith

variable {A : Type} [Fintype A] [DecidableEq A]

def portion (a : A) (obs : Path → A) (f : Potential) (p : Path) :=
  if obs p = a then f p else 0

def cell (i : ℕ) (a : A) (obs : Path → A) (f : Potential) :=
  layer (portion a obs f) i

omit [Fintype A] in
theorem cell_nn (i : ℕ) (a : A) (obs : Path → A) (f : Potential) (h : ∀ p, 0 ≤ f p) :
    0 ≤ cell i a obs f :=
  layer_nn _ _ fun p ↦ by unfold portion; split <;> simp [h]

theorem cost_cells (i : ℕ) (obs : Path → A) (f g : Mass n) :
    layer (entropy (f,g)) i ≤ ∑ a, cost (cell i a obs f.val) (cell i a obs g.val) := by
  have eq : entropy (f,g) =
      fun p ↦ ∑ a, cost (portion a obs f.val p) (portion a obs g.val p) := by
    funext p
    rw [sum_eq_single (obs p)]
    · simp [entropy,portion]
    · intro a _ h
      simp [portion,Ne.symm h]
    · simp
  rw [eq,layer_sum]
  refine sum_le_sum fun a _ ↦ layer_cost _ _ _ ?_
  intro p _
  unfold portion
  split
  · exact ⟨f.nn _,g.nn _⟩
  · simp

def quoteCells (i N : ℕ) (obs : Path → A) (j : A → ℕ) (f g : Mass n) :=
  ∑ a, tangent N (j a) (cell i a obs f.val) (cell i a obs g.val)

theorem quoted_cells (i N : ℕ) (obs : Path → A) (j : A → ℕ) (hj : ∀ a, j a ≤ N)
    (f g : Mass n) :
    layer (entropy (f,g)) i ≤ quoteCells i N obs j f g :=
  (cost_cells i obs f g).trans (sum_le_sum fun a _ ↦ tangent_lower (hj a)
    (cell_nn _ _ _ _ f.nn) (cell_nn _ _ _ _ g.nn))

theorem observed_step (i N : ℕ) (obs : Path → A) (j k : A → ℕ)
    (hj : ∀ a, j a ≤ N) (hk : ∀ a, k a ≤ N) (L : PairLaw n) :
    remaining (output L) i ≤ remaining (input L) i +
      (quoteCells i N obs j L.a L.b + quoteCells i N obs k L.c L.d) := by
  have h := layer_le _ _ i (fun p _ ↦ entropy_step L p)
  rw [layer_add] at h
  unfold forward at h
  rw [layer_add (entropy (L.a,L.b))] at h
  exact h.trans (add_le_add_right (add_le_add (quoted_cells _ _ _ _ hj _ _)
    (quoted_cells _ _ _ _ hk _ _)) _)

theorem arbitrary_walk (N : ℕ) (obs : ℕ → Path → A) (j k : ℕ → A → ℕ)
    (hj : ∀ i a, j i a ≤ N) (hk : ∀ i a, k i a ≤ N)
    (R : ℕ → Gate n) (L : ℕ → PairLaw n)
    (fit : ∀ i < n, input (L i) = R i ∧ output (L i) = R (i+1)) :
    (∑ i ∈ range n, gain (R i) i) ≤ entropy (R 0) [] + ∑ i ∈ range n,
      (quoteCells (i+1) N (obs i) (j i) (L i).a (L i).b +
        quoteCells (i+1) N (obs i) (k i) (L i).c (L i).d) := by
  apply remaining_bound
  intro i hi
  rw [← (fit i hi).1,← (fit i hi).2]
  exact observed_step _ _ _ _ _ (hj i) (hk i) _

end
end BeeKEM.GateFlow
