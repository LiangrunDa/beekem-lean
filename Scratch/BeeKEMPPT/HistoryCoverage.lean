import Scratch.BeeKEMPPT.HistoryCylinders

noncomputable section
namespace JointRows.Bee.History

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open Trained (Train Valid loaded view)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

open Finset
open scoped BigOperators

variable (t : Train) (N k : ℕ → ℕ) (u : ListAt)

def coverage (z : ℕ) (s : State) : ℝ :=
  𝔼 v : Tape (N z), cost k u z (extend s v)

theorem nn (z : ℕ) (s : State) : 0 ≤ coverage N k u z s :=
  expect_nonneg fun _ _ ↦ cost_nn _ _ _ _

theorem atMost (z : ℕ) (s : State) : coverage N k u z s ≤ 1 := by
  simpa only [coverage,Fintype.expect_const] using
    (expect_le_expect (s := univ) (f := fun v : Tape (N z) ↦ cost k u z (extend s v))
      (g := fun _ ↦ (1:ℝ)) (fun _ _ ↦ cost_le _ _ _ _))

theorem compare_mass (z : ℕ) (f : State → ℝ)
    (le : ∀ s ∈ (records p t z).support, |f s| ≤ coverage N k u z s) :
    (∑' s, (records p t z s).toReal * |f s|) ≤
      ∑' s, (records p t z s).toReal * coverage N k u z s := by
  refine Summable.tsum_le_tsum (fun s ↦ ?_) ?_ ?_
  · by_cases h : s ∈ (records p t z).support
    · exact mul_le_mul_of_nonneg_left (le s h) ENNReal.toReal_nonneg
    rw [((records p t z).apply_eq_zero_iff _).mpr h,ENNReal.toReal_zero,zero_mul,zero_mul]
  · refine PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun s h ↦ ?_
    rw [abs_abs]
    exact (le s h).trans (atMost _ _ _ _ _)
  · refine PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun s _ ↦ ?_
    rw [abs_of_nonneg (nn _ _ _ _ _)]
    exact atMost _ _ _ _ _

def Cover (z : ℕ) (s : State) (D : Finset (Fin (N z))) (r : Tape (N z)) : Prop :=
  ∀ v : Tape (N z), (∀ i ∈ D, v i = r i) → Listed k u z (extend s v)

theorem cost_of_cover {z : ℕ} {s : State} {D : Finset (Fin (N z))} {r : Tape (N z)}
    (a : Cover N k u z s D r) : 1 / (2 : ℝ) ^ D.card ≤ coverage N k u z s := by
  refine cylinder D r _ (fun _ ↦ cost_nn _ _ _ _) fun v h ↦ ?_
  simp only [cost,ite_eq_left (a v h),le_refl]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem coverage_small (hk : HKR S w) (ht : Valid t)
    (hn : ComputableInPolyTime N encUnary encUnary)
    (hb : ComputableInPolyTime k encUnary encUnary) (hu : Quick u) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ z, 0 < bits z →
      (∑' s, (records p t z s).toReal * coverage N k u z s) ≤ (ε z : ℝ) := by
  obtain ⟨ε,hε,h⟩ := mass p _ k u (shake_fast t N ht hn) hk hb hu
  refine ⟨ε,hε,fun z hz ↦ ?_⟩
  unfold coverage
  rw [← average]
  refine h z hz _ (fun s _ ↦ ?_) fun s _ hs ↦ ?_
  · rw [abs_of_nonneg (cost_nn _ _ _ _)]
    exact cost_le _ _ _ _
  · by_contra hn
    exact hs (by simp [cost,hn])

theorem adaptive (hk : HKR S w) (ht : Valid t)
    (hn : ComputableInPolyTime N encUnary encUnary)
    (hb : ComputableInPolyTime k encUnary encUnary) (hu : Quick u) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ z, 0 < bits z →
      ∀ (l : State → ℝ) (D : State → Finset (Fin (N z))) (r : State → Tape (N z)),
      (∀ s ∈ (records p t z).support, |l s| ≤ 1) →
      (∀ s ∈ (records p t z).support, l s ≠ 0 → Cover N k u z s (D s) (r s)) →
      (∑' s, (records p t z s).toReal * (|l s| / 2 ^ (D s).card)) ≤ (ε z : ℝ) := by
  obtain ⟨ε,hε,h⟩ := coverage_small p t N k u hk ht hn hb hu
  refine ⟨ε,hε,fun z hz l D r unit cert ↦ ?_⟩
  have e (s) : |l s / (2:ℝ) ^ (D s).card| = |l s| / (2:ℝ) ^ (D s).card := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (2 : ℝ) ^ _)]
  have le : ∀ s ∈ (records p t z).support,
      |l s / (2:ℝ) ^ (D s).card| ≤ coverage N k u z s := by
    intro s hs
    rw [e]
    by_cases zero : l s = 0
    · rw [zero,abs_zero,zero_div]
      exact nn _ _ _ _ _
    exact (div_le_div_of_nonneg_right (unit s hs) (by positivity)).trans
      (cost_of_cover N k u (cert s hs zero))
  simpa only [e] using (compare_mass p t N k u z (fun s ↦ l s / (2:ℝ) ^ (D s).card) le).trans
    (h z hz)

end JointRows.Bee.History
