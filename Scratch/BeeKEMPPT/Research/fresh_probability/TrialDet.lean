import Mathlib.Basic.Real.Sign
import Scratch.BeeKEMPPT.Research.matrix.PublicSelected

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators NNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

namespace PairDiff

variable {I : Type}

def det (h q : I → ℝ) (i j : I) := h i * q j - q i * h j

theorem stable (h q : I → ℝ) (i j : I) :
    det h q i j = det (fun u => h u - q u) q i j := by
  unfold det
  ring

theorem supported (h q : I → ℝ) {i j : I} (hn : det h q i j ≠ 0) :
    (h i ≠ 0 ∨ h j ≠ 0) ∧ (h i ≠ q i ∨ h j ≠ q j) ∧ (q i ≠ 0 ∨ q j ≠ 0) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hc
    exact hn (by simp [det,hc])
  · by_contra! hc
    exact hn (by simp [det,hc])
  · by_contra! hc
    exact hn (by simp [det,hc])

variable [Fintype I]

def mass (q : I → ℝ) := 𝔼 i, |q i|

def load (h q : I → ℝ) := (𝔼 i, Real.sign (q i) * h i) / mass q

def paired (h q : I → ℝ) :=
  if mass q = 0 then 𝔼 i, (h i - q i)
  else (𝔼 i, 𝔼 j, det h q i j * Real.sign (q j)) / mass q

theorem formula (h q : I → ℝ) :
    paired h q = (𝔼 i, (h i - q i)) +
      (if mass q = 0 then 0 else 1 - load h q) * (𝔼 i, q i) := by
  by_cases hz : mass q = 0
  · simp [paired,hz]
  have eq (i j : I) : det h q i j * Real.sign (q j) = h i * |q j| - q i * (Real.sign (q j) * h j) := by
    unfold det
    rcases lt_trichotomy (q j) 0 with h'|h'|h'
    · rw [Real.sign_of_neg h',abs_of_neg h']
      ring
    · simp [h']
    rw [Real.sign_of_pos h',abs_of_pos h']
    ring
  have he : (𝔼 i, 𝔼 j, det h q i j * Real.sign (q j)) =
      (𝔼 i, h i) * mass q - (𝔼 i, q i) * (𝔼 j, Real.sign (q j) * h j) := by
    simp only [eq,mass,expect_sub_distrib,← mul_expect,← expect_mul]
  rw [paired,ite_eq_right hz,he,ite_eq_right hz,load,expect_sub_distrib]
  field_simp
  ring

theorem gap (h q : I → ℝ) (hc : ∀ i, |Real.sign (q i) * h i| ≤ 2 * |q i|) :
    |paired h q - (𝔼 i, (h i - q i))| ≤ 3 * |𝔼 i, q i| := by
  have hm : |𝔼 i, Real.sign (q i) * h i| ≤ 2 * mass q := by
    refine (abs_expect_le _ _).trans ?_
    rw [mass,mul_expect]
    exact expect_le_expect fun i _ => hc i
  have hp : 0 ≤ mass q := expect_nonneg fun _ _ => abs_nonneg _
  rw [formula,add_sub_cancel_left,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split
  · norm_num
  · rename_i hz
    have hl : |load h q| ≤ 2 := by
      rw [load,abs_div,abs_of_nonneg hp]
      exact (div_le_iff₀ (lt_of_le_of_ne hp (Ne.symm hz))).mpr hm
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

def solo (h q : I → ℝ) (i : I) := if q i = 0 then h i else 0

def opposed (h q : I → ℝ) (i j : I) :=
  if q i * q j < 0 then det h q i j * Real.sign (q j) else 0

omit [Fintype I] in
theorem split_point (h q : I → ℝ) (i j : I) :
    det h q i j * Real.sign (q j) + det h q j i * Real.sign (q i) =
      solo h q i * |q j| + |q i| * solo h q j + 2 * opposed h q i j := by
  unfold solo opposed det
  rcases lt_trichotomy (q i) 0 with hi|hi|hi <;>
    rcases lt_trichotomy (q j) 0 with hj|hj|hj
  · simp [hi.ne,hj.ne,Real.sign_of_neg hi,Real.sign_of_neg hj,
      not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hi.le hj.le)]
    ring
  · simp [hj,Real.sign_of_neg hi,abs_of_neg hi,mul_comm]
  · simp [hi.ne,hj.ne',Real.sign_of_neg hi,Real.sign_of_pos hj,
      mul_neg_of_neg_of_pos hi hj]
    ring
  · simp [hi,Real.sign_of_neg hj,abs_of_neg hj]
  · simp [hi,hj]
  · simp [hi,Real.sign_of_pos hj,abs_of_pos hj]
  · simp [hi.ne',hj.ne,Real.sign_of_pos hi,Real.sign_of_neg hj,
      mul_neg_of_pos_of_neg hi hj]
    ring
  · simp [hj,Real.sign_of_pos hi,abs_of_pos hi,mul_comm]
  · simp [hi.ne',hj.ne',Real.sign_of_pos hi,Real.sign_of_pos hj,
      not_lt.mpr (mul_nonneg hi.le hj.le)]
    ring

theorem split_score (h q : I → ℝ) :
    paired h q = (𝔼 i, solo h q i) + (𝔼 i, 𝔼 j, opposed h q i j) / mass q := by
  by_cases hz : mass q = 0
  · have all (i : I) : q i = 0 := abs_eq_zero.mp
      ((Finset.expect_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hz i (mem_univ _))
    simp [paired,hz,solo,all]
  have swap : (𝔼 i, 𝔼 j, det h q j i * Real.sign (q i)) =
      (𝔼 i, 𝔼 j, det h q i j * Real.sign (q j)) := expect_comm _ _ _
  have hs : (𝔼 i, 𝔼 j, (det h q i j * Real.sign (q j) + det h q j i * Real.sign (q i))) =
      𝔼 i, 𝔼 j, (solo h q i * |q j| + |q i| * solo h q j + 2 * opposed h q i j) :=
    expect_congr rfl fun i _ => expect_congr rfl fun j _ => split_point h q i j
  simp only [expect_add_distrib,swap] at hs
  simp only [← mul_expect,← expect_mul] at hs
  rw [paired,ite_eq_right hz]
  field_simp
  unfold mass
  linarith only [hs]

end PairDiff

namespace Run

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)
    (hd : 0 < g.N g.z → 0 < g.D g.z)

abbrev Repeat := g.PairSeed × Bits (bits g.z)

abbrev realSelection (x : g.Site) (c : g.Common) : Public.Data g :=
  ((g.commonScene c c.2.2.2.1 (fun _ => false)).index hd x.1 x.2 true,x)

def single (c : g.Common) (x : g.Site) (y e : Bool) (w : g.Repeat) : ℝ :=
  let s := g.commonScene c w.1 w.2
  let j := s.index hd x.1 x.2 true
  corner (s.out j x.1 x.2 e (if y then g.actualKey s.p else g.idealKey s.p))

def charged (c : g.Common) (x : g.Site) (y : Bool) :=
  g.weight c * PairDiff.paired (g.single hd c x y true) (g.single hd c x y false)

def prior (c : g.Common) (x : g.Site) (y : Bool) :=
  g.weight c * 𝔼 w, (g.single hd c x y true w - g.single hd c x y false w)

theorem chosen_eq (c : g.Common) (x : g.Site) :
    g.chosenMean hd c x = g.prior hd c x true - g.prior hd c x false := by
  rw [prior,prior,uniform_product,uniform_product]
  simp only [mul_expect,← expect_sub_distrib,← mul_sub,chosenMean]
  refine expect_congr rfl fun b _ => expect_congr rfl fun k _ => ?_
  simp only [single,Scene.privateRead,Scene.across,Scene.atSlot,Bool.false_eq_true,↓reduceIte]
  ring

theorem single_abs (c : g.Common) (x : g.Site) (y e : Bool) (w : g.Repeat) :
    |g.single hd c x y e w| ≤ 2 :=
  corner_abs_le_two _ _ _ _ _ _ _ _ _

theorem scale (c : g.Common) (x : g.Site) (y e : Bool) (w : g.Repeat) :
    |g.single hd c x y e w| ≤ (g.single hd c x y e w)^2 := by
  have h (a b d f : Bool) :
      let r := Indexed.value a - Indexed.value b - Indexed.value d + Indexed.value f
      |r| ≤ r^2 := by
    cases a <;> cases b <;> cases d <;> cases f <;> norm_num [Indexed.value]
  exact h _ _ _ _

theorem single_wgap (c : g.Common) (x : g.Site) (y : Bool) :
    g.weight c * (𝔼 w, g.single hd c x y false w) =
      Public.wgap g true y c (g.realSelection hd x c) -
      Public.wgap g false y c (g.realSelection hd x c) := by
  rw [uniform_product]
  simp only [Public.wgap,Public.conditional,← expect_sub_distrib,← mul_sub]
  refine congrArg _ (expect_congr rfl fun b _ => expect_congr rfl fun k _ => ?_)
  change corner _ = _
  unfold corner Public.delta Public.leaf
  dsimp only [realSelection]
  ring

theorem charge_gap (c : g.Common) (x : g.Site) (y : Bool) :
    |g.charged hd c x y - g.prior hd c x y| ≤
      3 * |Public.wgap g true y c (g.realSelection hd x c) -
        Public.wgap g false y c (g.realSelection hd x c)| := by
  rw [← g.single_wgap hd c x y,charged,prior,← mul_sub,abs_mul,abs_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (PairDiff.gap _ _ fun w => ?_) (abs_nonneg _)
  rw [abs_mul,mul_comm]
  have h : |Real.sign (g.single hd c x y false w)| ≤ |g.single hd c x y false w| := by
    let r := g.single hd c x y false w
    have hs : |r| ≤ |r|^2 := by simpa only [sq_abs] using g.scale hd c x y false w
    by_cases hr : r = 0
    · change |Real.sign r| ≤ |r|
      simp [hr]
    have ho : 1 ≤ |r| := by
      nlinarith only [hs,abs_pos.mpr hr]
    change |Real.sign r| ≤ |r|
    rcases Real.sign_apply_eq_of_ne_zero r hr with a | a <;> simpa [a] using ho
  exact mul_le_mul (g.single_abs hd c x y true w) h (abs_nonneg _) (by norm_num)

def detTotal :=
  𝔼 c, ∑ x, (g.charged hd c x true - g.charged hd c x false)

theorem average_abs {I : Type} [Fintype I] [Nonempty I] (F : I → ℝ)
    {a : ℝ≥0} (h : (𝔼 i, (F i)^2) ≤ a) :
    (𝔼 i, |F i|) ≤ (NNReal.sqrt a : ℝ) := by
  have le := mean_sq (fun i => |F i|)
  simp only [sq_abs] at le
  nlinarith only [le.trans h,NNReal.coe_nonneg (NNReal.sqrt a),
    show (NNReal.sqrt a : ℝ)^2 = (a : ℝ) by rw [← NNReal.coe_pow,NNReal.sq_sqrt]]

theorem one_gap (x : g.Site) (y : Bool) {a b : ℝ≥0}
    (h₁ : (𝔼 c, (Public.wgap g true y c (g.realSelection hd x c))^2) ≤ a)
    (h₂ : (𝔼 c, (Public.wgap g false y c (g.realSelection hd x c))^2) ≤ b) :
    |(𝔼 c, g.charged hd c x y) - 𝔼 c, g.prior hd c x y| ≤
    3 * ((NNReal.sqrt a : ℝ) + (NNReal.sqrt b : ℝ)) := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun c _ => g.charge_gap hd c x y).trans ?_)
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (expect_le_expect fun c _ => abs_sub _ _).trans ?_
  rw [expect_add_distrib]
  exact add_le_add (average_abs _ h₁) (average_abs _ h₂)

theorem total_gap {a b d e : ℝ≥0}
    (h₁ : ∀ x, (𝔼 c, (Public.wgap g true true c (g.realSelection hd x c))^2) ≤ a)
    (h₂ : ∀ x, (𝔼 c, (Public.wgap g false true c (g.realSelection hd x c))^2) ≤ b)
    (h₃ : ∀ x, (𝔼 c, (Public.wgap g true false c (g.realSelection hd x c))^2) ≤ d)
    (h₄ : ∀ x, (𝔼 c, (Public.wgap g false false c (g.realSelection hd x c))^2) ≤ e) :
    |g.detTotal hd - g.chosenTotal hd| ≤
    ((g.N g.z : ℝ) * ((g.q g.z + 1 : ℕ) : ℝ)) *
    (3 * (((NNReal.sqrt a : ℝ) + (NNReal.sqrt b : ℝ)) +
      ((NNReal.sqrt d : ℝ) + (NNReal.sqrt e : ℝ)))) := by
  let z : ℝ := 3 * (((NNReal.sqrt a : ℝ) + (NNReal.sqrt b : ℝ)) +
      ((NNReal.sqrt d : ℝ) + (NNReal.sqrt e : ℝ)))
  have each (x : g.Site) : |(𝔼 c, (g.charged hd c x true - g.charged hd c x false)) -
        𝔼 c, g.chosenMean hd c x| ≤ z := by
    simp only [g.chosen_eq hd,expect_sub_distrib]
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    unfold z
    rw [mul_add]
    exact add_le_add (g.one_gap hd x true (h₁ x) (h₂ x))
      (g.one_gap hd x false (h₃ x) (h₄ x))
  rw [detTotal,chosenTotal,expect_sum_comm,expect_sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => each x).trans ?_)
  simp [Site,Wide.Slot,z]

def hit (c : g.Common) (x : g.Site) (e : Bool) (w : g.Repeat) : Prop :=
  let s := g.commonScene c w.1 w.2
  let j := s.index hd x.1 x.2 true
  let t := s.cells j x.1
  let z := s.chosen x.1 x.2 hd e
  ∃ a m u, z x.1 = j ∧ t a m j x.1 ≠ t (!a) m j x.1 ∧
    (z u).val + 1 = g.D g.z ∧ t a m (z u) u ≠ t a (!m) (z u) u ∧
    (j.val + 1 < g.D g.z → u ≠ x.1)

def different (c : g.Common) (x : g.Site) (y : Bool) (w : g.Repeat) : Prop :=
  let s := g.commonScene c w.1 w.2
  let j := s.index hd x.1 x.2 true
  let key := if y then g.actualKey s.p else g.idealKey s.p
  ∃ a m, s.out j x.1 x.2 true key a m ≠ s.out j x.1 x.2 false key a m

theorem single_diff {c : g.Common} {x : g.Site} {y : Bool} {w : g.Repeat}
    (h : g.single hd c x y true w ≠ g.single hd c x y false w) :
    g.different hd c x y w ∧
      ∀ u, (g.pairAt (c.2.2.1 u)).1 ≠ (g.pairAt c.2.2.2.1).1 := by
  constructor
  · dsimp only [different]
    by_contra! no
    exact h (congrArg corner (funext fun a => funext fun m => no a m))
  intro u hu
  let s := g.commonScene c w.1 w.2
  have eq : s.sub false = s.sub true := g.proxy_eq s.o s.a ⟨u,hu⟩
  unfold s at eq
  apply h
  unfold single
  simp only [Scene.out,Scene.book,eq]

theorem single_hit {c : g.Common} {x : g.Site} {y e : Bool} {w : g.Repeat}
    (ha : ∀ u, (g.pairAt (c.2.2.1 u)).1 ≠ (g.pairAt c.2.2.2.1).1)
    (h : g.single hd c x y e w ≠ 0) : g.hit hd c x e w := by
  let s := g.commonScene c w.1 w.2
  let j := s.index hd x.1 x.2 true
  exact touches_both (g.player x.2) g.z (g.coins s.p) (g.label s.p) (s.book x.1 e)
    (g.root s.p) (s.focusAt j) (if y then g.actualKey s.p else g.idealKey s.p)
      hd (s.current j x.1 ha) (s.top j x.1) h

theorem solo_hit (c : g.Common) (x : g.Site) (y : Bool) (w : g.Repeat)
    (hn : PairDiff.solo (g.single hd c x y true) (g.single hd c x y false) w ≠ 0) :
    g.hit hd c x true w ∧ g.different hd c x y w := by
  unfold PairDiff.solo at hn
  split at hn
  · rename_i hq
    have he : g.single hd c x y true w ≠ g.single hd c x y false w := by rwa [hq]
    obtain ⟨hc,ha⟩ := g.single_diff hd he
    exact ⟨g.single_hit hd ha hn,hc⟩
  exact False.elim (hn rfl)

theorem opposed_hits (c : g.Common) (x : g.Site) (y : Bool) (w w' : g.Repeat)
    (hn : PairDiff.opposed (g.single hd c x y true) (g.single hd c x y false) w w' ≠ 0) :
    ¬g.switched hd c x ∧
    (g.hit hd c x true w ∨ g.hit hd c x true w') ∧
    g.hit hd c x false w ∧ g.hit hd c x false w' ∧
    (g.different hd c x y w ∨ g.different hd c x y w') := by
  unfold PairDiff.opposed at hn
  split at hn
  case isFalse => exact False.elim (hn rfl)
  rename_i neg
  obtain ⟨hq,hq'⟩ := mul_ne_zero_iff.mp neg.ne
  obtain ⟨ht,hdiff,_⟩ := PairDiff.supported _ _ (mul_ne_zero_iff.mp hn).1
  have H : (g.different hd c x y w ∨ g.different hd c x y w') ∧
      ∀ u, (g.pairAt (c.2.2.1 u)).1 ≠ (g.pairAt c.2.2.2.1).1 := by
    rcases hdiff with a | b
    · exact ⟨Or.inl (g.single_diff hd a).1,(g.single_diff hd a).2⟩
    exact ⟨Or.inr (g.single_diff hd b).1,(g.single_diff hd b).2⟩
  have f := g.single_hit hd H.2 hq
  refine ⟨?_,ht.imp (g.single_hit hd H.2) (g.single_hit hd H.2),f,
    g.single_hit hd H.2 hq',H.1⟩
  intro change
  obtain ⟨_,_,_,he,_⟩ := f
  exact change he.symm

end Run

section Security
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]
    {B : Indexed.Family TrialRun.Memory} {code : TrialRun.Memory ↪ Word}

theorem det_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time code B) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 →
        let g := original S W m q r B z k
        ∀ hd, |g.detTotal hd - g.privateTotal| ≤ ε z := by
  obtain ⟨a,ha,A₁⟩ := Public.one_selected p hk ht true true
  obtain ⟨b,hb,A₂⟩ := Public.one_selected p hk ht false true
  obtain ⟨d,hd,A₃⟩ := Public.one_selected p hk ht true false
  obtain ⟨e,he,A₄⟩ := Public.one_selected p hk ht false false
  obtain ⟨l,hl,L⟩ := Public.switched_small p hk ht
  have size := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  have width := (TrialTape.count_time p p.size.height).polynomiallyBounded
  have aux := ((ha.sqrt.add hb.sqrt).add (hd.sqrt.add he.sqrt)).polynomiallyBounded_mul (.const 3)
  refine ⟨_,(aux.polynomiallyBounded_mul (width.mul size)).add hl,?_⟩
  intro z k pos up g hd
  simp only [NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_mul,Nat.cast_ofNat,Pi.add_apply,NNReal.coe_add]
  refine (abs_sub_le _ (g.chosenTotal hd) _).trans (add_le_add ?_ (L z k pos up hd))
  exact g.total_gap hd
    (fun x => A₁ z k pos up (g.realSelection hd x))
    (fun x => A₂ z k pos up (g.realSelection hd x))
    (fun x => A₃ z k pos up (g.realSelection hd x))
    (fun x => A₄ z k pos up (g.realSelection hd x))

end Security

#print axioms PairDiff.split_score
#print axioms PairDiff.stable
#print axioms PairDiff.supported
#print axioms PairDiff.gap
#print axioms Run.charge_gap
#print axioms Run.total_gap
#print axioms Run.solo_hit
#print axioms Run.opposed_hits
#print axioms det_small

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
