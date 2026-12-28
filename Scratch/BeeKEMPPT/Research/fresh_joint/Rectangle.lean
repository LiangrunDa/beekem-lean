module

public import Scratch.BeeKEMPPT.Research.fresh_joint.Conditional
public import Scratch.BeeKEMPPT.Research.fresh_joint.Corners
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace JointRows.Bee.Rect

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open scoped NNReal BigOperators
open JointRows.Corners

abbrev Tape (n : ℕ) := Fin n → Bool

def prob (g : ProbComp Bool) := (ProbComp.eval g true).toReal

theorem eval_tape (n : ℕ) (f : W → PMF Bool) :
    ((BitString.uniformList n).bind f true).toReal =
      𝔼 t : Tape n, (f (List.ofFn t) true).toReal := by
  rw [BitString.uniformList,PMF.bind_map,PMF.uniformOfFintype_bind_apply_toReal,
    Fintype.expect_eq_sum_div_card]
  rfl

theorem expect_pair {A B : Type} [Fintype A] [Fintype B] (g : A × B → ℝ) :
    (𝔼 x, g x) = 𝔼 a, 𝔼 b, g (a,b) := by
  simpa using Finset.expect_product Finset.univ Finset.univ g

abbrev Seed {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) :=
  Tape (S.pairs z).length

abbrev Branch {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) :=
  Seed S z × Seed S z × Tape (S.coins z).length

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (priv : Bool) (d : Reader)

def key (z : ℕ) (s : Seed S z) := p.program.pair (z,List.ofFn s)

def share (z : ℕ) (i j : Seed S z) :=
  p.program.share (z,(key p z i).1,(key p z j).2)

theorem shared (z : ℕ) (i j : Seed S z) : share p z i j = share p z j i := by
  simp only [share,key,p.good.keys z,p.good.share z]
  rw [← S.pointwise z j, ← S.pointwise z i, (S.K z).symmetry]

def view := if priv then full else seen

def info (z : ℕ) (a : Seed S z) (x : Branch S z) : W :=
  let c := p.program.encrypt (((z,(key p z x.2.1).2),share p z x.1 a),List.ofFn x.2.2)
  view priv z (key p z a,(key p z x.1).1,(key p z x.2.1).1,c)

def response (z : ℕ) (a : Seed S z) (x : Branch S z) (y : Seed S z) (t : W) :=
  prob (d ((z,info p priv z a x),pair (key p z y).1 t))

def edge (z : ℕ) (a : Seed S z) (x : Branch S z) (y : Seed S z) :=
  𝔼 u : Tape (bits z), (response p priv d z a x y (share p z x.2.1 y) -
                        response p priv d z a x y (List.ofFn u))

theorem rate_eq (z : ℕ) (b : Bool) :
    (rate (rows p) (view priv) (labels p) d b z true).toReal =
      𝔼 a, 𝔼 x, 𝔼 y, 𝔼 u : Tape (bits z),
        response p priv d z a x y (if b then share p z x.2.1 y else List.ofFn u) := by
  cases priv <;>
    simp only [rate,rows,trial,labels,gen,view,seen,full,ProbComp.eval_bind,ProbComp.eval_pure,
      BitString.eval_sampleList,PMF.bind_bind,PMF.pure_bind,left_pair,eval_tape,expect_pair,
      Bool.false_eq_true,ite_true,ite_false,response,info,key,share,prob]

theorem gap_eq (z : ℕ) :
    (gap (rows p) (view priv) (labels p) d z : ℝ) =
      |𝔼 a, 𝔼 x, 𝔼 y, edge p priv d z a x y| := by
  rw [gap,Game.coe_advantage,Game.coe_succProbability,Game.coe_succProbability,rate_eq,rate_eq]
  simp only [edge,Bool.false_eq_true,ite_true,ite_false,Finset.expect_sub_distrib]

def flipWith (z : ℕ) (row tag k : W) (target : ProbComp Bool) :=
  calibratedTest (d ((z,row),pair tag k))
    (BitString.sampleList (bits z) >>= fun u ↦ d ((z,row),pair tag u)) target

def payload (z : ℕ) (v tag : W) (y f m : W × W) (coin : W) :=
  let old := left (left (right v))
  let a := if priv then left old else old
  let k := p.program.share (z,a,f.2)
  let c := p.program.encrypt (((z,m.2),k),coin)
  let h := pair m.1 (pair (pair old f.1) c)
  flipWith (bits := bits) d z v y.1 (p.program.share (z,left v,y.2))
    (flipWith (bits := bits) d z h (left tag) (p.program.share (z,left tag,m.2))
      (flipWith (bits := bits) d z h y.1 (p.program.share (z,m.1,y.2)) (d ((z,v),tag))))

def rectangle : Reader := fun i ↦ do
  let y ← gen p i.1.1
  let f ← gen p i.1.1
  let m ← gen p i.1.1
  let c ← BitString.sampleList (S.coins i.1.1).length
  payload p priv d i.1.1 i.1.2 i.2 y f m c

theorem fast (hd : Fast d) : Fast (rectangle p priv d) := by
  have hg := p.good.time.pair
  have he := p.good.time.encrypt
  have hs := p.good.time.share
  have hp := p.size.pairs
  have hc := p.size.coins
  have hb := p.size.secret
  unfold Fast at hd ⊢
  cases priv <;> realize_ppt [rectangle,payload,gen,flipWith]

variable (z : ℕ) (a : Seed S z) (x : Branch S z) (q y : Seed S z)
    (j : Branch S z) (t u : W)

theorem flip_gap (g h : ProbComp Bool) :
    let f := flipWith (bits := bits) d z (info p priv z a x) (key p z q).1 (share p z x.2.1 q)
    prob (f g) - prob (f h) = edge p priv d z a x q * (prob g - prob h) := by
  simp only [flipWith,prob,probability_calibratedTest,edge,response,Finset.expect_sub_distrib,
    Fintype.expect_const,ProbComp.eval_bind,BitString.eval_sampleList,eval_tape]
  ring

theorem assemble :
    payload p priv d z (info p priv z a x) (pair (key p z q).1 t)
      (key p z y) (key p z j.1) (key p z j.2.1) (List.ofFn j.2.2) =
    flipWith (bits := bits) d z (info p priv z a x) (key p z y).1 (share p z x.2.1 y)
      (flipWith (bits := bits) d z (info p priv z a j) (key p z q).1 (share p z j.2.1 q)
        (flipWith (bits := bits) d z (info p priv z a j) (key p z y).1 (share p z j.2.1 y)
          (d ((z,info p priv z a x),pair (key p z q).1 t)))) := by
  have h1 := shared p z a j.1
  have h2 := shared p z q j.2.1
  unfold share at h1 h2
  cases priv <;> simp only [payload,info,view,full,seen,share,Bool.false_eq_true,ite_true,
    ite_false,left_pair,right_pair,h1,h2]

theorem rectangle_response :
    response p priv (rectangle p priv d) z a x q t =
      𝔼 y, 𝔼 j : Branch S z,
        prob (payload p priv d z (info p priv z a x) (pair (key p z q).1 t)
          (key p z y) (key p z j.1) (key p z j.2.1) (List.ofFn j.2.2)) := by
  simp only [response,prob,rectangle,gen,ProbComp.eval_bind,ProbComp.eval_pure,
    BitString.eval_sampleList,PMF.bind_bind,PMF.pure_bind,eval_tape,expect_pair,key]

theorem rectangle_difference :
    response p priv (rectangle p priv d) z a x q t -
        response p priv (rectangle p priv d) z a x q u =
      𝔼 y, 𝔼 j, edge p priv d z a x y * (edge p priv d z a j q *
        (edge p priv d z a j y *
          (response p priv d z a x q t - response p priv d z a x q u))) := by
  rw [rectangle_response,rectangle_response,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  rw [assemble,assemble,flip_gap,flip_gap,flip_gap]
  rfl

theorem rectangle_edge :
    edge p priv (rectangle p priv d) z a x q =
      𝔼 y, 𝔼 j, edge p priv d z a x y * (edge p priv d z a j q *
        (edge p priv d z a j y * edge p priv d z a x q)) := by
  conv_lhs => unfold edge
  simp_rw [rectangle_difference]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_expect,← Finset.mul_expect,← Finset.mul_expect]
  rfl

theorem box_eq :
    (gap (rows p) (view priv) (labels p) (rectangle p priv d) z : ℝ) =
      box (edge p priv d z) := by
  rw [gap_eq]
  simp_rw [rectangle_edge]
  rw [← box_expand,abs_of_nonneg (box_nonneg _)]

def fourth (z : ℕ) : ℝ≥0 := ⟨box (edge p priv d z),box_nonneg _⟩

theorem fourth_eq :
    fourth p priv d = gap (rows p) (view priv) (labels p) (rectangle p priv d) :=
  funext fun n ↦ NNReal.eq (box_eq p priv d n).symm

theorem gap_le :
    gap (rows p) (view priv) (labels p) d z ≤ NNReal.sqrt (NNReal.sqrt (fourth p priv d z)) := by
  rw [NNReal.le_sqrt_iff_sq_le,NNReal.le_sqrt_iff_sq_le]
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_pow,NNReal.coe_pow,gap_eq,sq_abs,← pow_mul]
  exact avg_pow _

theorem iff_fourth :
    Secure (rows p) (view priv) (labels p) ↔
      ∀ g, Fast g → Negligible (fourth p priv g) := by
  constructor
  · intro h g hg
    rw [fourth_eq]
    exact h _ (fast p priv g hg)
  · intro h g hg
    exact negligible_of_le (h g hg).sqrt.sqrt (gap_le _ _ _)

theorem scalar_fourth :
    Secure (rows p) full (labels p) ↔ ∀ g, Fast g → Negligible (fourth p true g) :=
  iff_fourth p true

theorem weighted_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Seed S z → Branch S z → H) (V : Seed S z → Seed S z → H)
    (hu : ∀ a x, ‖U a x‖ ≤ 1) (hv : ∀ a q, ‖V a q‖ ≤ 1) :
    |weighted (edge p priv d z) U V| ≤
      (NNReal.sqrt (NNReal.sqrt (fourth p priv d z)) : ℝ) := by
  rw [Real.coe_sqrt,Real.coe_sqrt,Real.le_sqrt (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs]
  refine (Real.le_sqrt (sq_nonneg _) (by positivity)).mpr ?_
  rw [← pow_mul]
  exact weighted_pow _ U V hu hv

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem public_fourth (hk : HKR S w) (se : SingleCPA S w) (hd : Fast d) :
    Negligible (fourth p false d) :=
  (iff_fourth p false).mp (public_secure p hk se) d hd

theorem public_joint (hk : HKR S w) (se : SingleCPA S w) (hd : Fast d) :
    ∃ ε, Negligible ε ∧ ∀ (z : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (U : Seed S z → Branch S z → H) (V : Seed S z → Seed S z → H),
      (∀ a x, ‖U a x‖ ≤ 1) → (∀ a q, ‖V a q‖ ≤ 1) →
        |weighted (edge p false d z) U V| ≤ (ε z : ℝ) :=
  ⟨_, (public_fourth p d hk se hd).sqrt.sqrt,
    fun z _ _ _ U V hu hv ↦ weighted_le p false d z U V hu hv⟩

end JointRows.Bee.Rect

#print axioms JointRows.Bee.Rect.fast
#print axioms JointRows.Bee.Rect.box_eq
#print axioms JointRows.Bee.Rect.scalar_fourth
#print axioms JointRows.Bee.Rect.public_joint
