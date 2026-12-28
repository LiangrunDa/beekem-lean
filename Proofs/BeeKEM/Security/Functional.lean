module

public import Proofs.BeeKEM.Security.Challenge
public import Proofs.BeeKEM.CallBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory
open scoped NNReal ENNReal

variable {U Ω S R : Type} [DecidableEq U] {P : Suite}

inductive Fault (w : Sample U P) (κ : Nat) : Prop where
  | replay (xs : List Nat) (same : xs.toFinset = w.seen)
      (wrong : w.net.receive xs ≠ w.net.materialize w.seen)
  | merge (fork : w.net.dag.Fork w.seen)
      (wrong : (w.net.materialize w.seen).secret w.keys ≠ none)
  | event (i : Nat) (hi : i ∈ w.seen)
      (wrong : (w.net.historical w.seen i).secret w.keys ≠
        (w.ops i).output w.keys (w.net.materialize (w.net.dag.past i)))
  | process (i : Nat) (hi : i ∈ w.seen) (x : U) (p : P.PK)
      (member : (w.net.materialize (w.net.dag.past i)).key x = some p)
      (other : x ≠ (w.ops i).author)
      (wrong : let t := w.net.materialize (w.net.dag.past i)
               processMessage t (w.net.msg i) x (w.keys.sk p) ≠
                 ((w.ops i).next w.keys t, (w.ops i).output w.keys t))
  | recovery (i : Nat) (hi : i ∈ w.seen) (u x : U) (τ : Tape P) (n : Nat)
      (update : w.ops i = .update u τ)
      (member : (w.net.materialize (w.net.dag.past i)).Member x)
      (included : w.net.Bound (w.net.dag.atEvent i) x n)
      (recent : ((w.net.issued w.seen x).filter (n < ·)).card < κ)
      (wrong : w.net.recover w.seen i x (w.net.wallet w.keys w.seen x (.last κ)) ≠
        some (w.keys.sk (τ.key (w.net.materialize (w.net.dag.past i)).depth)))

theorem Fault.not_correct {w : Sample U P} {κ : Nat} (h : Fault w κ) : ¬ w.Correct := by
  intro ok
  cases h with
  | replay xs same wrong => exact wrong (ok.agree xs same)
  | merge fork wrong => exact wrong (ok.merge fork).1
  | event i hi wrong => exact wrong (ok.event i hi).2.1
  | process i hi x p member other wrong => exact wrong (ok.process i hi x p member other)
  | recovery i hi u x τ n update member included recent wrong =>
    exact wrong ((ok.updates i hi u τ update x member).2.2 κ n included recent)

def Checks (G : Game U Ω S R) (A : Player U R) (samples : Nat → Bool → Ω → Sample U P) :
    Prop :=
  ∀ κ, 1 ≤ κ → ∀ b ω, let t := G.run A κ (fun _ ↦ b) ω
                     BeePred t.dag κ t.log → t.autoWin = true → Fault (samples κ b ω) κ

variable {G : Game U Ω S R} {A : Player U R} {samples : Nat → Bool → Ω → Sample U P}
  {κ c m n : Nat} {ε : ℝ≥0}

theorem Checks.locate (aligned : G.Checks A samples) (hk : 1 ≤ κ) (b : Bool) (ω : Ω)
    (safe : BeePred (G.run A κ (fun _ ↦ b) ω).dag κ (G.run A κ (fun _ ↦ b) ω).log)
    (auto : (G.run A κ (fun _ ↦ b) ω).autoWin = true) :
    ∃ j < (samples κ b ω).calls.length, (samples κ b ω).ErrorAt j :=
  Sample.locate (aligned κ hk b ω safe auto).not_correct

def updateIds (qs : List (Query U)) : List Nat :=
  qs.filterMap fun q ↦ match q with
    | .update _ i => some i
    | _ => none

theorem within_of_log {w : Sample U P} {qs : List (Query U)}
    (adds : RecordsAdds w.net w.seen qs)
    (updates : ∀ i ∈ w.seen, w.net.isUpdate i = true → IsUpdate qs i)
    (ua : (updateIds qs).length ≤ m) (aa : addCount qs ≤ n) : w.Within m n := by
  have sub : (w.seen.sort.filter w.net.isUpdate).toFinset ⊆ (updateIds qs).toFinset := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    obtain ⟨u, hu⟩ := updates i ((Finset.mem_sort _).mp h₁) h₂
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.update u i, hu, rfl⟩)
  have le := (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans ua)
  rw [List.toFinset_card_of_nodup ((w.seen.sort_nodup _).filter _)] at le
  exact ⟨by simpa [Network.updatesOn, List.countP_eq_length_filter] using le,
    (adds_le_log adds).trans aa⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem automatic_le (aligned : G.Checks A samples) (hk : 1 ≤ κ) (b : Bool)
    (operations : ∀ ω, (samples κ b ω).Within m n)
    (se : ∀ j < m * (2 * n + 1), μ {ω | (samples κ b ω).ErrorAt j} ≤ (ε : ℝ≥0∞)) :
    G.automatic μ A κ b ≤ (m : ℝ) * (2 * n + 1) * ε := by
  let wins := {ω | let t := G.run A κ (fun _ ↦ b) ω
                   BeePred t.dag κ t.log ∧ t.autoWin = true}
  have sub : wins ⊆ {ω | ¬ (samples κ b ω).Correct} :=
    fun ω h ↦ (aligned κ hk b ω h.1 h.2).not_correct
  have le : μ wins ≤ ((m * (2 * n + 1) : Nat) : ℝ≥0∞) * ε := by
    apply le_trans (measure_mono sub)
    simpa using Sample.operation_failure_bound μ (samples κ b) m n ε operations se
  have finite : ((m * (2 * n + 1) : Nat) : ℝ≥0∞) * ε ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  change (μ wins).toReal ≤ _
  have real := ENNReal.toReal_mono finite le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  simpa using real

theorem automatic_zero (aligned : G.Checks A samples) (hk : 1 ≤ κ) (b : Bool)
    (perfect : ∀ ω, ∀ e ∈ (samples κ b ω).calls, e.ok) : G.automatic μ A κ b = 0 := by
  have empty : {ω | let t := G.run A κ (fun _ ↦ b) ω
                    BeePred t.dag κ t.log ∧ t.autoWin = true} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω h
    obtain ⟨j, _, e, he, bad⟩ := aligned.locate hk b ω h.1 h.2
    exact bad (perfect ω e (List.mem_of_getElem? he))
  rw [automatic, empty, measureReal_empty]

variable {B C : Type*} [Nonempty B] [Nonempty C] [IsProbabilityMeasure μ]
  {H : B → Bool → ℝ} {E : C → Bool → ℝ} {bs : Finset B} {cs : Finset C}

theorem functional_score_bound (budget : G.Budget A c n)
    (sim : G.PathSimulations P μ A c H E bs cs)
    (meas : ∀ k, 1 ≤ k → MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ false) ω)})
    (aligned : G.Checks A samples)
    (operations : ∀ k, 1 ≤ k → ∀ b ω, (samples k b ω).Within m n)
    (se : ∀ k, 1 ≤ k → ∀ b, ∀ j < m * (2 * n + 1),
      μ {ω | (samples k b ω).ErrorAt j} ≤ (ε : ℝ≥0∞)) :
    ∃ b : B, ∃ a : C, ∀ k : Nat, 1 ≤ k →
      G.advantage μ A k ≤ 1/2 + (c : ℝ) * (Nat.clog 2 (n+2) : ℝ) *
        (Hybrid.gap H b + Hybrid.gap E a) + (m : ℝ) * (2 * n + 1) * ε := by
  obtain ⟨b, a, h⟩ := counted_score_bound budget sim meas
  refine ⟨b, a, fun k hk ↦ (h k hk).trans (add_le_add le_rfl ?_)⟩
  have each (bit : Bool) := automatic_le aligned hk bit (operations k hk bit) (se k hk bit)
  exact (div_le_div_of_nonneg_right (add_le_add (each true) (each false)) zero_le_two).trans_eq
    (by ring)

theorem perfect_score_bound (budget : G.Budget A c n)
    (sim : G.PathSimulations P μ A c H E bs cs)
    (meas : ∀ k, 1 ≤ k → MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ false) ω)})
    (aligned : G.Checks A samples)
    (perfect : ∀ k, 1 ≤ k → ∀ b ω, ∀ e ∈ (samples k b ω).calls, e.ok) :
    ∃ b : B, ∃ a : C, ∀ k : Nat, 1 ≤ k →
      G.advantage μ A k ≤ 1/2 + (c : ℝ) * (Nat.clog 2 (n+2) : ℝ) *
        (Hybrid.gap H b + Hybrid.gap E a) := by
  obtain ⟨b, a, h⟩ := counted_score_bound budget sim meas
  refine ⟨b, a, fun k hk ↦ ?_⟩
  have zero (bit : Bool) := automatic_zero (μ := μ) aligned hk bit (perfect k hk bit)
  simpa [zero] using h k hk

theorem logged_score_bound (budget : G.Budget A c n)
    (sim : G.PathSimulations P μ A c H E bs cs)
    (meas : ∀ k, 1 ≤ k → MeasurableSet {ω | Accept k true (G.run A k (fun _ ↦ false) ω)})
    (aligned : G.Checks A samples)
    (logged : ∀ k, 1 ≤ k → ∀ b ω,
      let w := samples k b ω
      let qs := (G.run A k (fun _ ↦ b) ω).log
      RecordsAdds w.net w.seen qs ∧
        (∀ i ∈ w.seen, w.net.isUpdate i = true → IsUpdate qs i) ∧
        (updateIds qs).length ≤ m)
    (se : ∀ k, 1 ≤ k → ∀ b, ∀ j < m * (2 * n + 1),
      μ {ω | (samples k b ω).ErrorAt j} ≤ (ε : ℝ≥0∞)) :
    ∃ b : B, ∃ a : C, ∀ k : Nat, 1 ≤ k →
      G.advantage μ A k ≤ 1/2 + (c : ℝ) * (Nat.clog 2 (n+2) : ℝ) *
        (Hybrid.gap H b + Hybrid.gap E a) + (m : ℝ) * (2 * n + 1) * ε := by
  refine functional_score_bound budget sim meas aligned ?_ se
  intro k hk bit ω
  obtain ⟨ha, hu, hm⟩ := logged k hk bit ω
  exact within_of_log ha hu hm (budget k hk bit ω).2

end Proofs.BeeKEM.Security.Game
