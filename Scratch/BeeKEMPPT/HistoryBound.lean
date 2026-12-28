import Scratch.BeeKEMPPT.HistoryMenu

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

variable (t : Train) (k : ℕ → ℕ) (u : ListAt)

def Listed (z : ℕ) (s : State) : Prop := ∃ i ≤ k z, u ((z,field z s),i) = s.1.2

open Classical in
def select (z : ℕ) (s : State) : ℕ :=
  if h : Listed k u z s then h.choose else 0

theorem select_le (z : ℕ) (s : State) : select k u z s ≤ k z := by
  unfold select
  split
  · rename_i h
    exact h.choose_spec.1
  exact Nat.zero_le _

theorem select_eq (z : ℕ) (s : State) (h : Listed k u z s) :
    u ((z,field z s),select k u z s) = s.1.2 := by
  rw [select,dite_eq_left h]
  exact h.choose_spec.2

def atState (z : ℕ) (s : State) : ℝ :=
  bias (labels p) (atRow (inspect p u) (select k u z s)) (z,field z s)

theorem compare (z : ℕ) (hz : 0 < bits z) (l : State → ℝ)
    (unit : ∀ s ∈ (records p t z).support, |l s| ≤ 1)
    (diff : ∀ s ∈ (records p t z).support, l s ≠ 0 → Listed k u z s) :
    (∑' s, (records p t z s).toReal * |l s|) ≤
      4 * (selectedScore (records p t) field (labels p) (inspect p u) (select k u) z : ℝ) := by
  change _ ≤ 4 * (∑' s, (records p t z s).toReal * (atState p k u z s)^2)
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ?_ ?_
  · intro s
    by_cases hs : s ∈ (records p t z).support
    · by_cases h : l s = 0
      · rw [h,abs_zero,mul_zero]
        positivity
      have e := chosen_bias p u z hz s _ (original p t z hs) (select_eq k u z s (diff s hs h))
      rw [atState,e]
      nlinarith [mul_le_mul_of_nonneg_left (unit s hs)
        (show 0 ≤ (records p t z s).toReal from ENNReal.toReal_nonneg)]
    rw [((records p t z).apply_eq_zero_iff s).mpr hs, ENNReal.toReal_zero, zero_mul,
      zero_mul,mul_zero]
  · refine PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun s hs ↦ ?_
    simpa only [abs_abs] using unit s hs
  · apply Summable.mul_left
    refine PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun s _ ↦ ?_
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_bias _ _ _) 2).trans (by norm_num)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem mass (ht : Valid t) (hk : HKR S w)
    (hn : ComputableInPolyTime k encUnary encUnary) (hu : Quick u) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ z, 0 < bits z → ∀ l : State → ℝ,
      (∀ s ∈ (records p t z).support, |l s| ≤ 1) →
      (∀ s ∈ (records p t z).support, l s ≠ 0 → Listed k u z s) →
      (∑' s, (records p t z s).toReal * |l s|) ≤ (ε z : ℝ) := by
  obtain ⟨δ,small,g⟩ := secure_selection (records p t) field (labels p) k (inspect p u)
    (ready p) (secure p t ht hk) hn (timed p u hu)
  refine ⟨_,(small.add small).add (small.add small),fun z hz l unit diff ↦ ?_⟩
  have e := NNReal.coe_le_coe.mpr (g _ (select_le k u) z)
  refine (compare p t k u z hz l unit diff).trans ?_
  simp only [Pi.add_apply,NNReal.coe_add]
  linarith only [e]

end JointRows.Bee.History
