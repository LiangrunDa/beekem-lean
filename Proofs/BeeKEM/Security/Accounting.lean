module

public import Proofs.BeeKEM.Security.Main
public import Proofs.BeeKEM.Security.Depth

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory

variable {U Ω S R : Type} {B C : Type*} [MeasurableSpace Ω]
  {G : Game U Ω S R} {A : Player U R} {μ : Measure Ω} {κ c n : Nat}
  {H : B → Bool → ℝ} {E : C → Bool → ℝ} {bs : Finset B} {cs : Finset C}

noncomputable section

def cutOutput (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (c κ : Nat)
    (w : Nat → Bool) : ℝ :=
  G.outputProb μ A κ true (fun j ↦ if j < c then w j else false)

theorem cut_limited : Hybrid.Limited (G.cutOutput μ A c κ) c := by
  intro w v h
  unfold cutOutput
  congr 1
  funext j
  split
  · exact h j ‹_›
  · rfl

theorem cut_constant (bound : G.Budget A c n) (hk : 1 ≤ κ) (b : Bool) :
    G.cutOutput μ A c κ (fun _ ↦ b) = G.outputProb μ A κ true (fun _ ↦ b) := by
  have he (ω : Ω) :
      G.run A κ (fun j ↦ if j < c then b else false) ω = G.run A κ (fun _ ↦ b) ω := by
    symm
    apply execute_congr
    intro i _ hi
    have h : i < c := lt_of_lt_of_le (by simpa [run] using hi) (bound κ hk b ω).1
    exact (ite_eq_left h).symm
  unfold cutOutput outputProb
  simp_rw [he]

def Simulations (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (c L : Nat)
    (H : B → Bool → ℝ) (E : C → Bool → ℝ) (bs : Finset B) (cs : Finset C) : Prop :=
  ∀ κ, 1 ≤ κ → ∀ i < c, ∃ h ≤ Nat.clog 2 (L+1),
    Hybrid.SinglePath H E bs cs h (Hybrid.single (G.cutOutput μ A c κ) i true)
      (Hybrid.single (G.cutOutput μ A c κ) i false)

variable {L : Nat}

theorem paths (bound : G.Budget A c n) (sim : G.Simulations μ A c L H E bs cs)
    (hk : 1 ≤ κ) :
    Hybrid.Many H E bs cs c L (G.outputProb μ A κ true (fun _ ↦ true))
      (G.outputProb μ A κ true (fun _ ↦ false)) := by
  rw [← cut_constant bound hk, ← cut_constant bound hk false]
  exact Hybrid.Many.of_limited cut_limited (sim κ hk)

theorem gap_bound [Nonempty B] [Nonempty C] (bound : G.Budget A c n)
    (sim : G.Simulations μ A c L H E bs cs) :
    ∃ b : B, ∃ a : C, ∀ κ : Nat, 1 ≤ κ →
      |G.outputProb μ A κ true (fun _ ↦ true) - G.outputProb μ A κ true (fun _ ↦ false)| ≤
        2 * (c : ℝ) * (Nat.clog 2 (L+1) : ℝ) * (Hybrid.gap H b + Hybrid.gap E a) :=
  Hybrid.bound (real := fun k ↦ G.outputProb μ A k true (fun _ ↦ true))
    (ideal := fun k ↦ G.outputProb μ A k true (fun _ ↦ false)) (fun _ ↦ paths bound sim)

theorem sequential_path {P : Suite} [DecidableEq U] (K : Keys P) (u : U) (pk : P.PK)
    (as : List (Action U P)) (budget : additions as ≤ n) {r t : ℝ}
    (path : Hybrid.SinglePath H E bs cs (Trace.run K (.createGroup u pk) as).depth r t) :
    ∃ h ≤ Nat.clog 2 ((n+1)+1), Hybrid.SinglePath H E bs cs h r t :=
  ⟨_, depth_run_le K u pk budget, path⟩

def automatic (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (κ : Nat) (b : Bool) : ℝ :=
  μ.real {ω | let t := G.run A κ (fun _ ↦ b) ω
              BeePred t.dag κ t.log ∧ t.autoWin = true}

variable [IsProbabilityMeasure μ]

theorem score_le (b : Bool) :
    G.success μ A κ b ≤ G.outputProb μ A κ b (fun _ ↦ b) + G.automatic μ A κ b := by
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω h
  obtain ⟨safe, hwin | hguess⟩ := h
  · exact .inr ⟨safe, hwin⟩
  · exact .inl ⟨safe, hguess⟩

theorem disjoint_scores (w : Nat → Bool)
    (meas : MeasurableSet {ω | Accept κ true (G.run A κ w ω)}) :
    G.outputProb μ A κ false w + G.outputProb μ A κ true w ≤ 1 := by
  have hd : Disjoint {ω | Accept κ false (G.run A κ w ω)}
      {ω | Accept κ true (G.run A κ w ω)} := by
    apply Set.disjoint_left.mpr
    intro ω h₀ h₁
    exact Bool.false_ne_true (h₀.2.symm.trans h₁.2)
  rw [outputProb, outputProb, ← measureReal_union hd meas]
  exact measureReal_le_one

theorem score_bound [Nonempty B] [Nonempty C] (bound : G.Budget A c n)
    (sim : G.Simulations μ A c L H E bs cs)
    (meas : ∀ k, 1 ≤ k → MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ false) ω)}) :
    ∃ b : B, ∃ a : C, ∀ k : Nat, 1 ≤ k →
      G.advantage μ A k ≤ 1/2 + (c : ℝ) * (Nat.clog 2 (L+1) : ℝ) *
        (Hybrid.gap H b + Hybrid.gap E a) +
        (G.automatic μ A k true + G.automatic μ A k false) / 2 := by
  obtain ⟨b, a, h⟩ := Hybrid.fair_success_bound
    (real := fun k ↦ G.outputProb μ A k true (fun _ ↦ true))
    (ideal := fun k ↦ G.outputProb μ A k true (fun _ ↦ false))
    (idealZero := fun k ↦ G.outputProb μ A k false (fun _ ↦ false))
    (fun _ ↦ paths bound sim) (fun k hk ↦ disjoint_scores _ (meas k hk))
  refine ⟨b, a, fun k hk ↦ ?_⟩
  unfold advantage
  apply le_trans (div_le_div_of_nonneg_right (add_le_add (score_le true) (score_le false))
    zero_le_two)
  rw [add_add_add_comm, add_div]
  exact add_le_add (h k hk) le_rfl

end
end Proofs.BeeKEM.Security.Game
