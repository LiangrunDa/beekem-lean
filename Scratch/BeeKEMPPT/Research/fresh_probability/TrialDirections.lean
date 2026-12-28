import Scratch.BeeKEMPPT.Research.fresh_probability.TrialTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 580000

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type}

def energy (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) : ℝ :=
  𝔼 x, 𝔼 ω, 𝔼 t, (avg S W D N q L A z k x ω x t)^2

theorem diagonal_sq_le (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ)
    (A : Indexed.Family σ) (z k : ℕ) :
    (diagonal S W D N q L A z k)^2 ≤ energy S W D N q L A z k := by
  have h : diagonal S W D N q L A z k =
      𝔼 x, 𝔼 ω, 𝔼 t, avg S W D N q L A z k x ω x t := by
    rw [diagonal,expect_comm]
    refine expect_congr rfl fun x _ => expect_congr rfl fun ω _ => ?_
    simp only [avg]
    rw [expect_comm]
  rw [h,energy]
  exact (mean_sq _).trans (expect_le_expect fun _ _ =>
    (mean_sq _).trans (expect_le_expect fun _ _ => mean_sq _))

theorem energy_pair (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ)
    (A : Indexed.Family σ) (z k : ℕ) :
    energy S W D N q L A z k =
      𝔼 x, 𝔼 ω : Bits (L z), 𝔼 t, 𝔼 y, 𝔼 u, 𝔼 y', 𝔼 u',
        arm S W D N q A z k (List.ofFn ω) x x y t u *
          arm S W D N q A z k (List.ofFn ω) x x y' t u' := by
  simp only [energy,avg,pow_two,expect_mul]
  simp only [mul_expect]

theorem swap_identity {Y : Type*} [Fintype Y] (a b c d : Y → ℝ) :
    (𝔼 y, a y)^2 - (𝔼 y, b y)^2 =
      (𝔼 x, 𝔼 y, (a x + b x) * (a y - b y - c y + d y)) +
      ((𝔼 x, a x) + (𝔼 x, b x)) * ((𝔼 y, c y) - 𝔼 y, d y) := by
  simp only [← mul_expect,← expect_mul,expect_sub_distrib,expect_add_distrib]
  ring

section Raw
variable {D N : ℕ}

def pickLayer (A : Projection.Stages σ) (z : ℕ) (ω label old : Word)
    (hd : 0 < N → 0 < D) : Fin N → Fin D :=
  Projection.positions D N hd (A.plan (z,ω,label,old)).2

def view (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u : Word)
    (c : Fin D → Fin N → Word) : ℝ :=
  Indexed.value (Projection.score A z D N ω
    (label,pub,Fields.pair (Fields.pair old focus) (Fields.arr fun j => Fields.arr (c j)),u))

theorem view_run (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u : Word)
    (hd : 0 < N → 0 < D) (c : Fin D → Fin N → Word) :
    view A z ω label old pub focus u c =
      Indexed.value (A.run (z,(A.plan (z,ω,label,old)).1,focus,pub,
        Fields.arr (fun w => c (pickLayer A z ω label old hd w) w),u)) := by
  simp only [view,Projection.score,Fields.left_pair,Fields.right_pair]
  have eq : Projection.selected D N (A.plan (z,ω,label,old)).2
      (Fields.arr fun j => Fields.arr (c j)) =
      Fields.arr (fun w => c (pickLayer A z ω label old hd w) w) := by
    apply Fields.tab_eq
    intro i
    let j := pickLayer A z ω label old hd i
    have hv : Projection.layer D (A.plan (z,ω,label,old)).2 i.val = j.val := rfl
    rw [hv,Fields.get_arr,Fields.get_arr]
  rw [eq]

theorem view_change (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u : Word)
    (hd : 0 < N → 0 < D) {c d : Fin D → Fin N → Word}
    (h : view A z ω label old pub focus u c ≠ view A z ω label old pub focus u d) :
    ∃ w, c (pickLayer A z ω label old hd w) w ≠ d (pickLayer A z ω label old hd w) w := by
  by_contra! same
  apply h
  rw [view_run _ _ _ _ _ _ _ _ hd,view_run _ _ _ _ _ _ _ _ hd]
  simp_rw [same]

def corner (f : Bool → Bool → ℝ) : ℝ :=
  f true true - f false true - f true false + f false false

theorem corner_contact {f : Bool → Bool → ℝ} (h : corner f ≠ 0) :
    ∃ t b, f t b ≠ f (!t) b ∧ f t b ≠ f t (!b) := by
  have hor : ∃ b, f true b ≠ f false b := by
    by_contra! he
    apply h
    simp only [corner,he]
    ring
  have ver : ∃ t, f t true ≠ f t false := by
    by_contra! he
    apply h
    simp only [corner,he]
    ring
  obtain ⟨b,hb⟩ := hor
  obtain ⟨t,ht⟩ := ver
  exact ⟨t,b,by cases t <;> first | exact hb | exact hb.symm,
    by cases b <;> first | exact ht | exact ht.symm⟩

abbrev CellGrid (D N : ℕ) := Bool → Bool → Fin D → Fin N → Word

def Isolated (c : CellGrid D N) (j : Fin D) (v : Fin N) : Prop :=
  ∀ t b l w, c t b l w ≠ c (!t) b l w → l = j ∧ w = v

def LastOnly (c : CellGrid D N) : Prop :=
  ∀ t b l w, c t b l w ≠ c t (!b) l w → l.val + 1 = D

def response (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u : Word)
    (c : CellGrid D N) (t b : Bool) : ℝ :=
  view A z ω label old pub focus u (c t b)

theorem touches_current (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u : Word)
    (hd : 0 < N → 0 < D) {j : Fin D} {v : Fin N} {c : CellGrid D N}
    (hk : Isolated c j v) {t b : Bool}
    (ch : response A z ω label old pub focus u c t b ≠
      response A z ω label old pub focus u c (!t) b) :
    pickLayer A z ω label old hd v = j ∧ c t b j v ≠ c (!t) b j v := by
  obtain ⟨w,hw⟩ := view_change A z ω label old pub focus u hd (c := c t b) (d := c (!t) b) ch
  obtain ⟨hj,hv⟩ := hk t b _ w hw
  subst w
  exact ⟨hj,by rwa [hj] at hw⟩

theorem touches_both (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u : Word)
    (hd : 0 < N → 0 < D) {j : Fin D} {v : Fin N} {c : CellGrid D N}
    (hk : Isolated c j v) (hm : LastOnly c)
    (ch : corner (response A z ω label old pub focus u c) ≠ 0) :
    let layer := pickLayer A z ω label old hd
    ∃ t b w, layer v = j ∧ c t b j v ≠ c (!t) b j v ∧
      (layer w).val + 1 = D ∧ c t b (layer w) w ≠ c t (!b) (layer w) w ∧
      (j.val + 1 < D → w ≠ v) := by
  intro layer
  obtain ⟨t,b,ht,hb⟩ := corner_contact ch
  obtain ⟨hj,hk'⟩ := touches_current A z ω label old pub focus u hd hk ht
  obtain ⟨w,hw⟩ := view_change A z ω label old pub focus u hd (c := c t b) (d := c t (!b)) hb
  have hl := hm t b _ w hw
  refine ⟨t,b,w,hj,hk',hl,hw,?_⟩
  intro hlt hEq
  rw [hEq,hj] at hl
  exact hlt.ne hl

theorem corner_abs_le_two (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u : Word)
    (c : CellGrid D N) : |corner (response A z ω label old pub focus u c)| ≤ 2 := by
  have h : ∀ t b, 0 ≤ response A z ω label old pub focus u c t b ∧
      response A z ω label old pub focus u c t b ≤ 1 := by
    intro t b
    unfold response view Indexed.value
    split <;> norm_num
  unfold corner
  exact abs_le.mpr (by constructor <;>
    linarith [(h true true).1,(h true false).1,(h false true).1,(h false false).1,
      (h true true).2,(h true false).2,(h false true).2,(h false false).2])

def piece (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u u' : Word)
    (c : CellGrid D N) : ℝ :=
  corner (response A z ω label old pub focus u c) -
    corner (response A z ω label old pub focus u' c)

theorem piece_zero (A : Projection.Stages σ) (z : ℕ) (ω label old pub focus u u' : Word)
    (hd : 0 < N → 0 < D) {j : Fin D} {v : Fin N} {c : CellGrid D N}
    (hk : Isolated c j v) (miss : j ≠ pickLayer A z ω label old hd v) :
    piece A z ω label old pub focus u u' c = 0 := by
  have zero (w : Word) : corner (response A z ω label old pub focus w c) = 0 := by
    by_contra h
    obtain ⟨_,_,ht,_⟩ := corner_contact h
    exact miss (touches_current A z ω label old pub focus w hd hk ht).1.symm
  rw [piece,zero,zero,sub_self]

theorem piece_sum (A : Projection.Stages σ) (z : ℕ) (ω label old pub u u' : Word)
    (hd : 0 < N → 0 < D) (v : Fin N) (focus : Fin D → Word) (c : Fin D → CellGrid D N)
    (hk : ∀ j, Isolated (c j) j v) :
    ∑ j, |piece A z ω label old pub (focus j) u u' (c j)| ≤ 4 := by
  rw [sum_eq_single_of_mem (pickLayer A z ω label old hd v) (mem_univ _)]
  · unfold piece
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (corner_abs_le_two _ _ _ _ _ _ _ _ _)
      (corner_abs_le_two _ _ _ _ _ _ _ _ _)).trans (by norm_num)
  intro j _ hj
  rw [piece_zero A z ω label old pub (focus j) u u' hd (hk j) hj,abs_zero]

theorem direction_sum {I : Type*} [Fintype I] [Nonempty I] (A : I → Projection.Stages σ)
    (z : ℕ) (ω label old pub u u' : Word) (hd : 0 < N → 0 < D)
    (v : Fin N) (focus : Fin D → Word) (c : Fin D → CellGrid D N)
    (hk : ∀ j, Isolated (c j) j v) (a : Fin D → ℝ) (ha : ∀ j, |a j| ≤ 2) :
    ∑ j, |a j * (𝔼 i, piece (A i) z ω label old pub (focus j) u u' (c j)) / 8| ≤ 1 := by
  let e (i : I) (j : Fin D) := piece (A i) z ω label old pub (focus j) u u' (c j)
  calc
    _ ≤ ∑ j, 2 * (𝔼 i, |e i j|) / 8 := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (ha j) (abs_expect_le _ _) (abs_nonneg _) (by norm_num)) (by norm_num)
    _ = 2 * (𝔼 i, ∑ j, |e i j|) / 8 := by
      rw [← sum_div,expect_sum_comm,mul_sum]
    _ ≤ 2 * 4 / 8 := by
      have hj : (𝔼 i, ∑ j, |e i j|) ≤ 4 :=
        expect_le univ_nonempty fun i _ => piece_sum (A i) z ω label old pub u u' hd v focus c hk
      linarith
    _ = 1 := by norm_num

end Raw

theorem swap_bound {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (a b c d : X → Y → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hab : ∀ x, |(𝔼 y, a x y) + (𝔼 y, b x y)| ≤ 2)
    (hc : (𝔼 x, (𝔼 y, c x y)^2) ≤ δ^2)
    (hd : (𝔼 x, (𝔼 y, d x y)^2) ≤ δ^2) :
    |(𝔼 x, (𝔼 y, a x y)^2) - (𝔼 x, (𝔼 y, b x y)^2) -
      (𝔼 x, 𝔼 s, 𝔼 t, (a x s + b x s) * (a x t - b x t - c x t + d x t))| ≤ 4*δ := by
  have hr (e : X → Y → ℝ) (he : (𝔼 x, (𝔼 y, e x y)^2) ≤ δ^2) :
      (𝔼 x, |𝔼 y, e x y|) ≤ δ := by
    apply le_of_sq_le_sq _ hδ
    refine (mean_sq _).trans ?_
    simpa only [sq_abs] using he
  rw [← expect_sub_distrib,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 x, 2 * (|𝔼 y, c x y| + |𝔼 y, d x y|) := by
      refine expect_le_expect fun x _ => ?_
      rw [swap_identity (a x) (b x) (c x) (d x),add_sub_cancel_left,abs_mul]
      exact mul_le_mul (hab x) (abs_sub _ _) (abs_nonneg _) (by norm_num)
    _ ≤ 4*δ := by
      rw [← mul_expect,expect_add_distrib]
      linarith [hr c hc,hr d hd]

section Original
open Phase.Private Phase.Private.Window Levels.Family
open scoped NNReal ENNReal

variable {m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem energy_program (p : Inputs S W m q r) (err : Negligible S.honestError)
    (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    let d := Varying.height q
    let n := Scalar.poolSize m q
    let l := TrialTape.length S m q d r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      ((∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
        ∀ z k, 1 ≤ k → k ≤ q z+2 → energy S W d n q l A z k ≤ ε z) →
      FlexSecure hh S T) := by
  intro T d n l
  obtain ⟨A,fast,valid,_,close⟩ := program p err hh room a
  refine ⟨A,fast,valid,?_⟩
  rintro ⟨ε,hε,small⟩
  apply close
  refine ⟨fun z => ((NNReal.sqrt (ε z) : ℝ≥0) : ℝ),?_,?_⟩
  · simpa only [ENNReal.coe_nnreal_eq] using (PPT.negligible_iff _).mp hε.sqrt
  intro z k pos up
  change |diagonal S W d n q l A z k| ≤ ((NNReal.sqrt (ε z) : ℝ≥0) : ℝ)
  rw [← Real.norm_eq_abs,← coe_nnNorm,NNReal.coe_le_coe]
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe,NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,sq_abs]
  exact (diagonal_sq_le S W d n q l A z k).trans (small z k pos up)

end Original

#print axioms energy_program
#print axioms energy_pair
#print axioms swap_bound
#print axioms touches_both
#print axioms direction_sum

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
