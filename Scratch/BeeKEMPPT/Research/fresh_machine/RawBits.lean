module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateBias

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {n : ℕ} {J : Type} [Fintype J]

def splitGain (g : Gate n) (p : Path) :=
  entropy g p - (entropy g (false::p) + entropy g (true::p))

def proportional (g : Gate n) (p : Path) (x w : ℝ) :=
  g.1.val p = x*w ∧ g.2.val p = (1-x)*w

theorem proportional_cost {g : Gate n} {p : Path} {x w : ℝ} (h : proportional g p x w) :
    entropy g p = w * binEntropy x := by
  rw [entropy,h.1,h.2,cost_weighted]

theorem raw_gain (g : Gate n) (p : Path) (hp : p.length < n)
    {a b w x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b=1) (hw : 0 ≤ w)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h₀ : proportional g (false::p) x (a*w)) (h₁ : proportional g (true::p) y (b*w)) :
    (2*a*b*w)*(y-x)^2 ≤ splitGain g p := by
  have k : proportional g p (a*x+b*y) w := by
    refine ⟨?_,?_⟩
    · rw [g.1.split p hp,h₀.1,h₁.1]
      ring
    · rw [g.2.split p hp,h₀.2,h₁.2]
      linarith [congrArg (fun t : ℝ ↦ t*w) s]
  rw [splitGain,proportional_cost k,proportional_cost h₀,proportional_cost h₁]
  linarith [mul_le_mul_of_nonneg_right (binary_gain ha hb s hx hy) hw]

theorem sum_squares (x y : J → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (h : Fintype.card J * ε ≤ ∑ j, (y j - x j)) :
    (Fintype.card J:ℝ)*ε^2 ≤ ∑ j, (y j - x j)^2 := by
  have a := sum_le_sum (s := univ) (fun j _ ↦
    show 2*ε*(y j - x j)-ε^2 ≤ (y j-x j)^2 by nlinarith [sq_nonneg (y j - x j - ε)])
  simp only [sum_sub_distrib, ← mul_sum, sum_const,card_univ,nsmul_eq_mul] at a
  simp only [sum_sub_distrib] at h
  linarith [mul_le_mul_of_nonneg_left h he]

def Score (w : Mass n) (g : J → Gate n) (ε : ℝ) (p : Path) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
    w.val (false::p) = a*w.val p ∧ w.val (true::p) = b*w.val p ∧
    ∃ x y : J → ℝ, Fintype.card J * ε ≤ ∑ j, (y j - x j) ∧
      ∀ j, x j ∈ Set.Icc (0:ℝ) 1 ∧ y j ∈ Set.Icc (0:ℝ) 1 ∧
        proportional (g j) (false::p) (x j) (a*w.val p) ∧
        proportional (g j) (true::p) (y j) (b*w.val p)

def reserve (w : Mass n) (p : Path) :=
  (1/2 - log 2)*w.val p + branch w p

theorem score_gain {w : Mass n} {g : J → Gate n} {ε : ℝ} (he : 0 ≤ ε)
    (p : Path) (hp : p.length < n) (hs : Score w g ε p) :
    ((Fintype.card J:ℝ)*ε^2) * reserve w p ≤ ∑ j, splitGain (g j) p := by
  obtain ⟨a,b,ha,hb,s,k,l,x,y,score,z⟩ := hs
  have e : reserve w p ≤ 2*a*b*w.val p := by
    rw [reserve,branch,k,l,show b=1-a by linarith,cost_weighted]
    have t := mul_le_mul_of_nonneg_right (binary_shortfall ha hb s) (w.nn p)
    rw [show b=1-a by linarith] at t
    linarith
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (Fintype.card J:ℝ)*ε^2)).trans ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (sum_squares x y he score)
    (mul_nonneg (mul_nonneg (by positivity) hb) (w.nn p))).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ ↦ raw_gain _ p hp ha hb s (w.nn p)
    (z j).1 (z j).2.1 (z j).2.2.1 (z j).2.2.2

theorem layer_sum (f : J → Potential) (i : ℕ) :
    layer (fun p ↦ ∑ j, f j p) i = ∑ j, layer (f j) i := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [layer, ← sum_add_distrib]
    exact ih (fun j p ↦ f j (false::p)+f j (true::p))

theorem layer_split (g : Gate n) (i : ℕ) :
    layer (splitGain g) i = gain g i := by
  rw [gain,drop,eq_sub_iff_add_eq,layer, ← layer_add]
  apply layer_eq
  intro p _
  rw [splitGain,sub_add_cancel]

theorem layer_reserve (w : Mass n) {i : ℕ} (hi : i < n) :
    layer (reserve w) i = (1/2-log 2) * w.val [] + drop (total w) i := by
  unfold reserve
  rw [layer_add,layer_scale,layer_mass w hi.le,charge w hi]

theorem score_group (w : Mass n) (g : J → Gate n) {ε : ℝ} (he : 0 ≤ ε)
    {i : ℕ} (hi : i < n) (hs : ∀ p : Path, p.length = i → Score w g ε p) :
    ((Fintype.card J:ℝ)*ε^2) * ((1/2-log 2) * w.val [] + drop (total w) i) ≤
      ∑ j, gain (g j) i := by
  have h := layer_le _ _ i (fun p hp ↦ score_gain he p (by omega) (hs p hp))
  rw [layer_scale,layer_reserve w hi,layer_sum] at h
  simp only [layer_split] at h
  exact h

theorem entropy_min (w : Mass n) (r : ℕ)
    (leaf : ∀ p : Path, p.length = n → w.val p ≤ ((2:ℝ)^r / 2^n)*w.val []) :
    ((n:ℝ)-r)*log 2*w.val [] ≤ ∑ i ∈ range n, drop (total w) i := by
  have e := layer_le (total w) (fun p ↦ (log ((2:ℝ)^r/2^n) + log (w.val [])) * w.val p) n
    (fun p hp ↦ limit_log (by positivity) (w.nn p) (w.nn []) (leaf p hp))
  rw [layer_scale,layer_mass w le_rfl, log_div (by positivity) (by positivity),log_pow,log_pow] at e
  rw [sum_drop]
  change _ ≤ xlog (w.val []) - _
  unfold xlog
  linarith

theorem terminal_bound (w : Mass n) (r : ℕ)
    (leaf : ∀ p : Path, p.length = n → w.val p ≤ ((2:ℝ)^r / 2^n)*w.val [])
    (g : ℕ → J → Gate n) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ i, i < n → ∀ p : Path, p.length = i → Score w (g i) ε p) :
    ((Fintype.card J:ℝ)*ε^2) * ((n:ℝ)/2-r*log 2) * w.val [] ≤
      ∑ i ∈ range n, ∑ j, gain (g i j) i := by
  have v := sum_le_sum (s := range n) fun i hi ↦ score_group w (g i) he (mem_range.mp hi)
    (hs i (mem_range.mp hi))
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at v
  refine le_trans ?_ v
  rw [mul_assoc ((Fintype.card J:ℝ)*ε^2)]
  exact mul_le_mul_of_nonneg_left (by linarith [entropy_min w r leaf]) (by positivity)

end
end BeeKEM.GateFlow
