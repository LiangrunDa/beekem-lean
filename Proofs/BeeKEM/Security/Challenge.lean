module

public import Proofs.BeeKEM.Security.Accounting
public import Proofs.BeeKEM.Security.NetworkDepth

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory

variable {U : Type} {P : Suite} {N : Network U P} {s : View} {qs : List (Query U)}

def RecordsAdds (N : Network U P) (s : View) (qs : List (Query U)) : Prop :=
  ∀ i ∈ s, ∀ x p, N.msg i = .add x p → ∃ u, Query.add u x i ∈ qs

theorem adds_le_log (h : RecordsAdds N s qs) : addCountOn N s ≤ addCount qs := by
  let ids := (qs.filter Query.isAdd).map (fun q ↦ q.qtoop.getD 0)
  have sub : (s.filter fun i ↦ (N.msg i).added.isSome) ⊆ ids.toFinset := by
    intro i hi
    obtain ⟨his, ha⟩ := Finset.mem_filter.mp hi
    cases he : N.msg i with
    | add x p =>
      obtain ⟨u, hu⟩ := h i his x p he
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨.add u x i, List.mem_filter.mpr ⟨hu, rfl⟩, rfl⟩)
    | _ => simp [he, Message.added] at ha
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le ids)
  simpa [addCount, ids, List.countP_eq_length_filter, addCountOn] using le

variable [DecidableEq U]

structure Challenged (t : Transcript U) (j : Nat) (N : Network U P) (K : Keys P)
    (ops : Nat → Action U P) (s : View) (i : Nat) (patch : Patch P) : Prop where
  dag : N.dag = t.dag
  closed : N.dag.Closed s
  honest : N.Honest K ops s
  logged : RecordsAdds N s t.log
  present : i ∈ s
  target : ∃ x ctr, (t.log.filter Query.isChallenge)[j]? = some (.challenge x ctr i)
  update : ∃ u ds, N.msg i = .update u patch ds

theorem Challenged.length_le {t : Transcript U} {j i n : Nat} {K : Keys P}
    {ops : Nat → Action U P} {patch : Patch P} (h : Challenged t j N K ops s i patch)
    (budget : addCount t.log ≤ n) : patch.layers.length ≤ Nat.clog 2 (n + 2) := by
  obtain ⟨_, _, he⟩ := h.update
  exact honest_update_layers_le h.closed h.honest h.present ((adds_le_log h.logged).trans budget) he

namespace Game

variable {Ω S R : Type} {B C : Type*} [MeasurableSpace Ω]
  {G : Game U Ω S R} {A : Player U R} {μ : Measure Ω} {c n : Nat}
  {H : B → Bool → ℝ} {E : C → Bool → ℝ} {bs : Finset B} {cs : Finset C}

def PathSimulations (P : Suite) (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (c : Nat)
    (H : B → Bool → ℝ) (E : C → Bool → ℝ) (bs : Finset B) (cs : Finset C) : Prop :=
  ∀ κ, 1 ≤ κ → ∀ j < c,
    let f := Hybrid.single (G.cutOutput μ A c κ) j
    f true = f false ∨
      ∃ (b : Bool) (ω : Ω) (N : Network U P) (K : Keys P), ∃ ops s i patch,
        Challenged (G.run A κ (fun _ ↦ b) ω) j N K ops s i patch ∧
        Hybrid.SinglePath H E bs cs patch.layers.length (f true) (f false)

theorem PathSimulations.count (sim : G.PathSimulations P μ A c H E bs cs)
    (budget : G.Budget A c n) : G.Simulations μ A c (n+1) H E bs cs := by
  intro κ hk j hj
  rcases sim κ hk j hj with he | ⟨b, ω, N, K, ops, s, i, p, hc, path⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [he]
    exact .zero _
  · exact ⟨_, hc.length_le (budget κ hk b ω).2, path⟩

theorem counted_gap_bound [Nonempty B] [Nonempty C] (budget : G.Budget A c n)
    (sim : G.PathSimulations P μ A c H E bs cs) :
    ∃ b : B, ∃ a : C, ∀ κ : Nat, 1 ≤ κ →
      |G.outputProb μ A κ true (fun _ ↦ true) - G.outputProb μ A κ true (fun _ ↦ false)| ≤
        2 * (c : ℝ) * (Nat.clog 2 (n+2) : ℝ) * (Hybrid.gap H b + Hybrid.gap E a) :=
  gap_bound budget (sim.count budget)

theorem counted_score_bound [IsProbabilityMeasure μ] [Nonempty B] [Nonempty C]
    (budget : G.Budget A c n) (sim : G.PathSimulations P μ A c H E bs cs)
    (meas : ∀ k, 1 ≤ k → MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ false) ω)}) :
    ∃ b : B, ∃ a : C, ∀ k : Nat, 1 ≤ k →
      G.advantage μ A k ≤ 1/2 + (c : ℝ) * (Nat.clog 2 (n+2) : ℝ) *
        (Hybrid.gap H b + Hybrid.gap E a) +
        (G.automatic μ A k true + G.automatic μ A k false) / 2 :=
  score_bound budget (sim.count budget) meas

end Game
end Proofs.BeeKEM.Security
