module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GreedyPrice

@[expose] public section

namespace BeeKEM.GateFlow

open Finset

noncomputable section

def fairBit : Mass 1 where
  val p := if p = [] then 1 else 1/2
  nn p := by split <;> norm_num
  split p h := by
    have q : p = [] := List.length_eq_zero_iff.mp (by omega)
    norm_num [q]

variable {X A : Type*} {V E J : Type} [Fintype J]
    (src dst : E → V) (s : Finset E) (start : V → Prop) (t : J → V)

def Quoted (P B C : Roof X A) (z x y : X) (N : ℕ)
    (L : E → PairLaw 1) (r : ℝ) : Prop :=
  ∀ a, ∃ u : E → ℝ, Routes src dst s start t u ∧ (∀ e ∈ s, 0 ≤ u e) ∧
    (∑ e ∈ s, u e ≤ (Fintype.card J:ℝ) * s.card) ∧
    (B.price x a + C.price y a)/2 + volumePrice s u L N [] ≤
      P.price z a + r + (volumePrice s u L N [false] + volumePrice s u L N [true])

theorem select_raw (P B C : Roof X A) (r : ℝ) {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (he : 0 ≤ ε) (tight : 16*s.card ≤ N*ε^2)
    (mix : ∀ x, B.valid x → ∀ y, C.valid y →
      ∃ (z : X) (gate : V → Gate 1) (L : E → PairLaw 1), P.valid z ∧
        Score fairBit (fun j ↦ gate (t j)) ε [] ∧
        (∀ v, start v → gain (gate v) 0 = 0) ∧
        (∀ e ∈ s, input (L e) = gate (src e) ∧ output (L e) = gate (dst e)) ∧
        (∀ e ∈ s, tableMass (L e) [] = 1) ∧ Quoted src dst s start t P B C z x y N L r) :
    min B.value C.value + (Fintype.card J:ℝ)*ε^2/4 ≤ P.value + r := by
  refine greedy_drop P B C _ _ ?_
  intro x hx y hy
  obtain ⟨z,gate,L,hz,hs,orig,link,full,cost⟩ := mix x hx y hy
  refine ⟨z,hz,?_⟩
  intro a
  obtain ⟨u,flow,nn,budget,eq⟩ := cost a
  have h := joint_drop src dst s start t gate L u fairBit rfl rfl rfl he hs
    orig flow nn link
  have q := round_step s u L hN nn full h
  have g := grid_size s u hN (by positivity) budget tight
  linarith

theorem accumulated_raw (m : ℕ) (ε : ℝ) (v extra : ℕ → ℝ) (n : ℕ)
    (ok : 0 ≤ v n)
    (step : ∀ i < n, v (i+1) + m*ε^2/4 ≤ v i + extra i) :
    (n:ℝ)*m*ε^2/4 ≤ v 0 + ∑ i ∈ range n, extra i := by
  have t := cumulative v (fun _ ↦ m*ε^2/4) extra n ok step
  rw [sum_const,card_range,nsmul_eq_mul] at t
  exact le_trans (by ring_nf; exact le_rfl) t

end
end BeeKEM.GateFlow
