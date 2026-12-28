module

public import Proofs.BeeKEM.Security.Accuracy
public import Proofs.BeeKEM.PPT.Frontier.Layout
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Bounds

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal

noncomputable section

theorem square_le {K W : ℕ} {Δ δ : ℕ → ℝ} {ε signed : ℝ}
    (unit : ∀ j < K, |Δ j| ≤ 1) (err : ∀ j < K, |Δ j - δ j| ≤ ε)
    (readout : (W : ℝ) * signed = ∑ j ∈ Finset.range K, Δ j * δ j)
    {k : ℕ} (hk : k < K) :
    |Δ k|^2 ≤ (W : ℝ) * |signed| + (K : ℝ) * ε := by
  rw [sq_abs]
  calc
    _ ≤ ∑ j ∈ Finset.range K, (Δ j)^2 :=
      Finset.single_le_sum (f := fun j ↦ (Δ j)^2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr hk)
    _ ≤ ∑ j ∈ Finset.range K, (Δ j * δ j + ε) := by
      apply Finset.sum_le_sum
      intro j hj
      have lt := Finset.mem_range.mp hj
      rw [pow_two, ← sub_le_iff_le_add', ← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unit _ lt)).trans (err _ lt)
    _ = (W : ℝ) * signed + (K : ℝ) * ε := by
      rw [Finset.sum_add_distrib, ← readout, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)) _

def testGap (X : Bool → ℕ → PMF PPT.Word) (t : PPT.Test) (z : ℕ) : ℝ :=
  ((X true z).bind (t z) true).toReal - ((X false z).bind (t z) true).toReal

theorem of_squares {p : ℕ → ℕ → ℝ≥0∞}
    (tiny : UniformSmall (fun z k ↦ (p z k)^2)) : UniformSmall p := by
  apply UniformSmall.iff_accuracy.mpr
  intro d
  obtain ⟨l,bound⟩ := tiny.accuracy (d*2)
  refine ⟨l,fun z hz k hk ↦ ?_⟩
  have sq : ((z : ℝ≥0∞)^d * p z k)^2 ≤ 1 := by
    rw [mul_pow,← pow_mul]
    exact bound z hz k hk
  rw [pow_two] at sq
  exact le_of_not_gt fun h ↦ h.not_ge ((le_mul_of_one_le_right zero_le h.le).trans sq)

def Readout (X : Bool → ℕ → PMF PPT.Word) (Δ : ℕ → ℕ → ℝ)
    (K W : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ t : PPT.Test, Crypto.IsPPTTest t ∧ ∃ δ : ℕ → ℕ → ℝ, ∀ z,
    (∀ j < K z, |Δ z (j+1) - δ z j| ≤ ε z) ∧
    (W z : ℝ) * testGap X t z = ∑ j ∈ Finset.range (K z), Δ z (j+1) * δ z j

theorem all_windows {X : Bool → ℕ → PMF PPT.Word} {Δ : ℕ → ℕ → ℝ} {K : ℕ → ℕ}
    (secure : Crypto.ComputationallyIndistinguishable (X true) (X false))
    (pos : ∀ z, 1 ≤ K z)
    (clip : ∀ z k, 1 ≤ k → Δ z k = Δ z (min k (K z)))
    (unit : ∀ z k, 1 ≤ k → |Δ z k| ≤ 1)
    (build : ∀ d, ∃ (W : ℕ → ℕ) (ε : ℕ → ℝ), PolyBound W ∧
      Accuracy d (fun z _ ↦ ENNReal.ofReal ((K z : ℝ) * ε z)) ∧ Readout X Δ K W ε) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |Δ z k|) := by
  apply of_squares
  apply UniformSmall.by_approximation
  intro d
  obtain ⟨W,ε,poly,small,t,time,δ,realize⟩ := build d
  have tiny : Negligible (fun z ↦ ENNReal.ofReal |testGap X t z|) :=
    PPT.game_small (g := fun b z ↦ (X b z).bind (t z))
      (Crypto.computationallyIndistinguishable_iff_tests.mp secure t time)
  let a := fun z ↦ (W z : ℝ≥0∞) * ENNReal.ofReal |testGap X t z|
  refine ⟨_,fun z _ ↦ a z,small,⟨a,tiny.mul_poly poly,fun _ _ _ ↦ le_rfl⟩,?_⟩
  intro z k hk
  obtain ⟨err,read⟩ := realize z
  have sat := pos z
  have sq := square_le (Δ := fun j ↦ Δ z (j+1)) (fun j _ ↦ unit z _ (Nat.succ_pos j))
    err read (k := min k (K z) - 1) (by omega)
  rw [Nat.sub_add_cancel (le_min hk sat), ← clip z k hk] at sq
  rw [← ENNReal.ofReal_pow (abs_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal sq).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, add_comm]

end

def Q (q : ℕ → ℕ) (z : ℕ) := q z + 1
def M (m : ℕ → ℕ) (z : ℕ) := m z + 1
def K (q : ℕ → ℕ) (z : ℕ) := Q q z + 1
def B (q m : ℕ → ℕ) (z : ℕ) := Q q z * (M m z + 1)
def H (m : ℕ → ℕ) (z : ℕ) := 1 + Nat.clog 2 (M m z)
def T (h : ℕ) := ∑ j ∈ Finset.range h, (4 : ℕ) ^ j

theorem T_closed (h : ℕ) : 3 * T h + 1 = 4 ^ h := by
  unfold T
  induction h with
  | zero => simp
  | succ h ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem T_div (h : ℕ) : T h = 4 ^ h / 3 := by
  rw [← T_closed, Nat.mul_add_div (by decide : 3 > 0)]
  simp

theorem T_step (h : ℕ) : T (h+1) = 1 + 4 * T h := by
  have a := T_closed h
  have b := T_closed (h+1)
  rw [pow_succ] at b
  omega

theorem T_bound {f : ℕ → ℕ} (base : f 0 = 0)
    (step : ∀ h, f (h+1) ≤ 1 + 4 * f h) (h : ℕ) : f h ≤ T h := by
  induction h with
  | zero => simp [base]
  | succ h ih =>
    rw [T_step]
    exact (step h).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _)

theorem pad_lt {x : ℕ} (pos : 0 < x) : 2 ^ Nat.clog 2 x < 2 * x := by
  rcases (show 1 ≤ x from pos).eq_or_lt with eq | lt
  · simp [← eq]
  have high := Nat.clog_pos (by decide : 1 < 2) lt
  have lower := Nat.pow_pred_clog_lt_self 2 lt
  rw [show 2^Nat.clog 2 x = 2^(Nat.clog 2 x - 1 + 1) by rw [Nat.sub_add_cancel high],
    pow_succ, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left lower (by decide)

theorem T_quadratic (m : ℕ → ℕ) (z : ℕ) :
    T (H m z) < 16 * M m z ^ 2 ∧ T (H m z + 1) < 32 * M m z ^ 2 := by
  have h4 : 4 ^ H m z ≤ 16 * M m z ^ 2 := by
    rw [H, pow_add, pow_one, show (4:ℕ) ^ Nat.clog 2 (M m z) =
      (2 ^ Nat.clog 2 (M m z)) ^ 2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl]
    refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
      (pad_lt (x := M m z) (Nat.succ_pos _)).le 2)).trans_eq ?_
    ring
  have ht := T_closed (H m z)
  rw [T_step]
  omega

def tasks (m : ℕ → ℕ) (extra z : ℕ) := T (H m z + extra)
def cost (q m : ℕ → ℕ) (extra z : ℕ) := 2 * Q q z * B q m z * tasks m extra z

def R (q m : ℕ → ℕ) (extra d z : ℕ) :=
  K q z * cost q m extra z * z ^ d + 1

def slots (q m : ℕ → ℕ) (extra d z : ℕ) :=
  8 * K q z * Q q z * tasks m extra z * (B q m z + 1)^2 * (R q m extra d z + 1)^2

def width (q m : ℕ → ℕ) (extra d z : ℕ) := Nat.clog 2 (slots q m extra d z)
def W (q m : ℕ → ℕ) (extra d z : ℕ) := 2 ^ width q m extra d z

theorem padding (q m : ℕ → ℕ) (extra d z : ℕ) :
    slots q m extra d z ≤ W q m extra d z ∧ W q m extra d z < 2 * slots q m extra d z := by
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) _,pad_lt ?_⟩
  have ht : 0 < tasks m extra z := by
    unfold tasks H
    rw [Nat.add_assoc, Nat.add_comm 1, T_step]
    omega
  unfold slots
  have hq : 0 < Q q z := Nat.succ_pos _
  have hk : 0 < K q z := Nat.succ_pos _
  positivity

abbrev Fast (f : ℕ → ℕ) := ComputableInPolyTime f encUnary encUnary

variable {q m : ℕ → ℕ}

theorem Q_time (hq : Fast q) : Fast (Q q) := unary_add' hq (.const 1)
theorem M_time (hm : Fast m) : Fast (M m) := unary_add' hm (.const 1)
theorem K_time (hq : Fast q) : Fast (K q) := unary_add' (Q_time hq) (.const 1)
theorem B_time (hq : Fast q) (hm : Fast m) : Fast (B q m) :=
  unary_mul' (Q_time hq) (unary_add' (M_time hm) (.const 1))
theorem H_time (hm : Fast m) : Fast (H m) :=
  unary_add' (.const 1) ((unary_clog_const 2).comp (M_time hm))

theorem tasks_time (hm : Fast m) (extra : ℕ) : Fast (tasks m extra) := by
  have pow : Fast (fun z ↦ 4 ^ (H m z + extra)) := by
    simp only [H,pow_add]
    exact unary_mul' (unary_mul' (.const (4^1)) (unary_pow_clog_const (M_time hm) 4 2))
      (.const (4^extra))
  change Fast (fun z ↦ T (H m z + extra))
  simp only [T_div,Fast]
  exact unary_div' pow (.const 3)

theorem cost_time (hq : Fast q) (hm : Fast m) (extra : ℕ) : Fast (cost q m extra) :=
  unary_mul' (unary_mul' (unary_mul' (.const 2) (Q_time hq)) (B_time hq hm))
    (tasks_time hm extra)

theorem R_time (hq : Fast q) (hm : Fast m) (extra d : ℕ) : Fast (R q m extra d) :=
  unary_add' (unary_mul' (unary_mul' (K_time hq) (cost_time hq hm extra)) (unary_pow d))
    (.const 1)

theorem slots_time (hq : Fast q) (hm : Fast m) (extra d : ℕ) : Fast (slots q m extra d) :=
  unary_mul' (unary_mul' (unary_mul' (unary_mul' (unary_mul' (.const 8) (K_time hq))
    (Q_time hq)) (tasks_time hm extra))
    ((unary_pow 2).comp (unary_add' (B_time hq hm) (.const 1))))
    ((unary_pow 2).comp (unary_add' (R_time hq hm extra d) (.const 1)))

theorem width_time (hq : Fast q) (hm : Fast m) (extra d : ℕ) : Fast (width q m extra d) :=
  (unary_clog_const 2).comp (slots_time hq hm extra d)

theorem W_time (hq : Fast q) (hm : Fast m) (extra d : ℕ) : Fast (W q m extra d) :=
  unary_pow_clog_const (slots_time hq hm extra d) 2 2

theorem polynomial (hq : Fast q) (hm : Fast m) (extra d : ℕ) :
    PolyBound (Q q) ∧ PolyBound (M m) ∧ PolyBound (K q) ∧ PolyBound (B q m) ∧
    PolyBound (H m) ∧ PolyBound (tasks m extra) ∧ PolyBound (R q m extra d) ∧
    PolyBound (W q m extra d) :=
  ⟨PPT.Frontier.bounded (Q_time hq), PPT.Frontier.bounded (M_time hm),
    PPT.Frontier.bounded (K_time hq), PPT.Frontier.bounded (B_time hq hm),
    PPT.Frontier.bounded (H_time hm), PPT.Frontier.bounded (tasks_time hm extra),
    PPT.Frontier.bounded (R_time hq hm extra d), PPT.Frontier.bounded (W_time hq hm extra d)⟩

noncomputable section

def retryError (q m : ℕ → ℕ) (extra d z : ℕ) : ℝ :=
  (cost q m extra z : ℝ) / ((R q m extra d z : ℝ) + 1)

theorem sum_rows (q m : ℕ → ℕ) (extra d z : ℕ)
    (g f : Fin (Q q z) → Bool → ℝ)
    (row : ∀ i b, |g i b - f i b| ≤
      ((B q m z : ℝ) / ((R q m extra d z : ℝ) + 1)) * (tasks m extra z : ℝ)) :
    |(∑ i, (g i true - g i false)) - (∑ i, (f i true - f i false))| ≤
      retryError q m extra d z := by
  let e := ((B q m z : ℝ) / ((R q m extra d z : ℝ) + 1)) * (tasks m extra z : ℝ)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Q q z), (e + e) := by
      apply Finset.sum_le_sum
      intro i _
      rw [sub_sub_sub_comm]
      exact (abs_sub ..).trans (add_le_add (row i true) (row i false))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [e,retryError,cost]
      push_cast
      ring

theorem retry_accuracy (q m : ℕ → ℕ) (extra d : ℕ) :
    Accuracy d (fun z _ ↦ ENNReal.ofReal ((K q z : ℝ) * retryError q m extra d z)) := by
  refine ⟨0, fun z _ _ _ ↦ ?_⟩
  rw [← ENNReal.ofReal_natCast z, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_one.mpr
  rw [retryError, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul, mul_comm ((z : ℝ)^d)]
  unfold R
  push_cast
  exact le_trans (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)

theorem conclude {X : Bool → ℕ → PMF PPT.Word} {Δ : ℕ → ℕ → ℝ}
    (hq : Fast q) (hm : Fast m) (extra : ℕ)
    (secure : Crypto.ComputationallyIndistinguishable (X true) (X false))
    (clip : ∀ z k, 1 ≤ k → Δ z k = Δ z (min k (K q z)))
    (unit : ∀ z k, 1 ≤ k → |Δ z k| ≤ 1)
    (build : ∀ d, Readout X Δ (K q) (W q m extra d) (retryError q m extra d)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |Δ z k|) :=
  all_windows secure (fun _ ↦ Nat.succ_pos _) clip unit fun d ↦
    ⟨_,_,PPT.Frontier.bounded (W_time hq hm extra d),retry_accuracy q m extra d,build d⟩

end

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits r : ℕ → ℕ} {S : Setup P bits} {wire : PPT.Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem conclude_hkr {Δ : ℕ → ℕ → ℝ}
    (p : PPT.Frontier.Inputs S wire m q r) (secure : PPT.Frontier.HKR S wire) (extra : ℕ)
    (clip : ∀ z k, 1 ≤ k → Δ z k = Δ z (min k (K q z)))
    (unit : ∀ z k, 1 ≤ k → |Δ z k| ≤ 1)
    (build : ∀ d,
      Readout (PPT.keyLaw S (PPT.Wire.keyInput S wire PPT.Frontier.frame))
        Δ (K q) (W q m extra d) (retryError q m extra d)) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |Δ z k|) :=
  conclude p.size.queries p.size.members extra
    (X := PPT.keyLaw S (PPT.Wire.keyInput S wire PPT.Frontier.frame)) secure clip unit build

end BeeKEMVariants.Dynamic.D1Bounds
