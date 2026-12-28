import Proofs.BeeKEM.Security.PhaseCostPruneSampling
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
open Proofs.BeeKEM Proofs.BeeKEM.Security
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open scoped BigOperators

namespace BeeKEM.Research.FreshProbability.Experiment

noncomputable section

def ordered {X : Type} (b : Bool) (u : X × X) : X × X :=
  if b then u.swap else u

def parity (b d : Bool) : ℝ := if b ^^ d then -1 else 1

def contrast {X Y : Type} (Z : X → Y → ℝ) (x : X × X) (y : Y × Y) : ℝ :=
  (Z x.1 y.1 - Z x.1 y.2 - Z x.2 y.1 + Z x.2 y.2) / 2

theorem orientation {X Y : Type} (Z : X → Y → ℝ) (x : X × X) (y : Y × Y)
    (b d : Bool) :
    2 * (parity b d * contrast Z (ordered b x) (ordered d y)) =
      (Z x.1 y.1 - Z x.1 y.2) - (Z x.2 y.1 - Z x.2 y.2) := by
  cases b <;> cases d <;> simp [parity, contrast, ordered] <;> ring

theorem perm {X A : Type} [Fintype X] (b : Bool) (f : X → A) (g : A × A → ℝ) :
    (𝔼 x : X × X, g (ordered b (f x.1, f x.2))) =
    𝔼 x : X × X, g (f x.1, f x.2) := by
  cases b
  · rfl
  exact Fintype.expect_equiv (Equiv.prodComm X X) _ _ (fun _ ↦ rfl)

theorem independent {X Y A B : Type} [Fintype X] [Fintype Y]
    (f : X → A) (g : Y → B) (J : A × A → B × B → ℝ → ℝ) :
    (𝔼 b : Bool, 𝔼 d : Bool, 𝔼 x : X × X, 𝔼 y : Y × Y,
      J (ordered b (f x.1, f x.2)) (ordered d (g y.1, g y.2)) (parity b d)) =
    𝔼 r : Bool, 𝔼 x : X × X, 𝔼 y : Y × Y,
      J (f x.1, f x.2) (g y.1, g y.2) (if r then -1 else 1) := by
  suffices h : ∀ b : Bool, (𝔼 d : Bool, 𝔼 x : X × X, 𝔼 y : Y × Y,
      J (ordered b (f x.1, f x.2)) (ordered d (g y.1, g y.2)) (parity b d)) =
    𝔼 r : Bool, 𝔼 x : X × X, 𝔼 y : Y × Y,
      J (f x.1, f x.2) (g y.1, g y.2) (if r then -1 else 1) by
    simp_rw [h, Fintype.expect_const]
  intro b
  let shift : Bool ≃ Bool :=
    ⟨(b ^^ ·), (b ^^ ·), fun d ↦ by cases b <;> cases d <;> rfl,
      fun d ↦ by cases b <;> cases d <;> rfl⟩
  refine Fintype.expect_equiv shift _ _ (fun d ↦ ?_)
  rw [perm b f (fun x ↦ 𝔼 y : Y × Y, J x (ordered d (g y.1, g y.2)) (parity b d))]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  exact perm d g (fun y ↦ J (f x.1, f x.2) y (parity b d))

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)

abbrev PairTape := Bits (S.pairs z).length
abbrev CoinTape := Bits (S.coins z).length

def publicKey (x : PairTape S z) : (P z).PK := ((S.pairs z).run x).value.1
def privateKey (x : PairTape S z) : (P z).SK := ((S.pairs z).run x).value.2

theorem symmetric (a f : PairTape S z) :
    (P z).share (publicKey S z a) (privateKey S z f) =
    (P z).share (publicKey S z f) (privateKey S z a) := by
  unfold publicKey privateKey
  rw [← S.pointwise z f, ← S.pointwise z a]
  exact (S.K z).symmetry _ _

abbrev Read (P : Suite) (b k : ℕ) :=
  P.PK → Bits b → P.PK → P.PK → P.PK → P.CT → Bits b → Bits k → ℝ

variable {k : ℕ} (Z : Read (P z) (bits z) k)
    (a f m q : PairTape S z) (v u : Bits (bits z)) (ω : Bits k)

def evaluate (c : (P z).CT) (y : Bits (bits z)) : ℝ :=
  Z (publicKey S z a) (S.e z (privateKey S z a))
    (publicKey S z f) (publicKey S z m) (publicKey S z q) c y ω

def box (m : PairTape S z) (key : (P z).DK) (t : CoinTape S z) : (P z).CT :=
  (P z).enc key (privateKey S z m) ((S.coins z).run t).value

def candidate (m q : PairTape S z) : Bits (bits z) :=
  S.key z ((P z).share (publicKey S z q) (privateKey S z m))

def gap (key : (P z).DK) (t : CoinTape S z) : ℝ :=
  evaluate S z Z a f m q ω (box S z m key t) (candidate S z m q) -
  evaluate S z Z a f m q ω (box S z m key t) u

def observation (t₀ t₁ : CoinTape S z) (b d : Bool) : ℝ :=
  let c₀ := box S z m ((P z).share (publicKey S z a) (privateKey S z f)) t₀
  let c₁ := box S z m ((S.key z).symm v) t₁
  parity b d * contrast (evaluate S z Z a f m q ω)
    (ordered b (c₀,c₁)) (ordered d (candidate S z m q,u))

theorem sample (t₀ t₁ : CoinTape S z) (b d : Bool) :
    2 * observation S z Z a f m q v u ω t₀ t₁ b d =
      gap S z Z a f m q u ω ((P z).share (publicKey S z f) (privateKey S z a)) t₀ -
      gap S z Z a f m q u ω ((S.key z).symm v) t₁ := by
  unfold observation gap
  dsimp only
  rw [symmetric S z a f]
  exact orientation _ _ _ _ _

theorem coins :
    2 * (𝔼 t₀, 𝔼 t₁, 𝔼 b, 𝔼 d, observation S z Z a f m q v u ω t₀ t₁ b d) =
      (𝔼 t, gap S z Z a f m q u ω ((P z).share (publicKey S z f) (privateKey S z a)) t) -
      (𝔼 t, gap S z Z a f m q u ω ((S.key z).symm v) t) := by
  simp_rw [Finset.mul_expect, sample, Fintype.expect_const, Finset.expect_sub_distrib,
    Fintype.expect_const]

abbrev Base (r : ℕ) :=
  PairTape S z × PairTape S z × PairTape S z × Bits (bits z) × Bits r

def trueColumn (x : Base S z k) : ℝ :=
  let (f,m,q,_,ω) := x
  𝔼 u, 𝔼 t, gap S z Z a f m q u ω
    ((P z).share (publicKey S z f) (privateKey S z a)) t

def fairColumn (x : Base S z k) : ℝ :=
  let (f,m,q,v,ω) := x
  𝔼 u, 𝔼 t, gap S z Z a f m q u ω ((S.key z).symm v) t

def pairedColumn (x : Base S z k) : ℝ :=
  let (f,m,q,v,ω) := x
  𝔼 u, 𝔼 t₀, 𝔼 t₁, 𝔼 b, 𝔼 d, observation S z Z a f m q v u ω t₀ t₁ b d

theorem per_old :
    2 * (𝔼 x, pairedColumn S z Z a x) =
      (𝔼 x, trueColumn S z Z a x) - (𝔼 x, fairColumn S z Z a x) := by
  rw [Finset.mul_expect, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rcases x with ⟨f,m,q,v,ω⟩
  simp only [pairedColumn, trueColumn, fairColumn]
  rw [Finset.mul_expect, ← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun u _ ↦ coins S z Z a f m q v u ω

def fillColumn (pad : PairTape S z) (x : Base S z k) : ℝ :=
  let (f,m,q,v,ω) := x
  𝔼 u : Bits (bits z), 𝔼 t : CoinTape S z,
    let c := box S z pad ((S.key z).symm v) t
    let read := evaluate S z Z a f m q ω c
    read (candidate S z m q) - read u

def fairFill (pad : PairTape S z) (x : Base S z k) : ℝ :=
  let (f,m,q,v,ω) := x
  𝔼 u : Bits (bits z), 𝔼 t : CoinTape S z, 𝔼 r : Bits (bits z),
    let c := box S z pad ((S.key z).symm v) t
    let read := evaluate S z Z a f m q ω c
    read r - read u

theorem centered (pad : PairTape S z) (x : Base S z k) :
    fairFill S z Z a pad x = 0 := by
  rcases x with ⟨f,m,q,v,ω⟩
  simp only [fairFill]
  rw [Finset.expect_comm]
  refine Finset.expect_eq_zero fun t _ ↦ ?_
  simp_rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]

theorem square (pad : PairTape S z) :
    (𝔼 x, fairColumn S z Z a x)^2 =
      (𝔼 x, 𝔼 y, (fairColumn S z Z a x - fillColumn S z Z a pad x) *
        fairColumn S z Z a y) +
      (𝔼 x, 𝔼 y, (fillColumn S z Z a pad x - fairFill S z Z a pad x) *
        fairColumn S z Z a y) := by
  simp_rw [centered, sub_zero, ← Finset.mul_expect, ← Finset.expect_mul,
    Finset.expect_sub_distrib]
  ring

theorem abs_average {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, |f x|) ≤ Real.sqrt (𝔼 x, f x ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  let w := 𝔼 x, |f x|
  have h : 0 ≤ 𝔼 x, (f x ^ 2 - 2 * w * |f x| + w ^ 2) := by
    refine Finset.expect_nonneg fun x _ ↦ ?_
    rw [← sq_abs]
    nlinarith [sq_nonneg (|f x| - w)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const] at h
  change w ^ 2 ≤ _
  change 0 ≤ (𝔼 x, f x ^ 2) - 2 * w * w + w ^ 2 at h
  linarith

theorem aggregate (pad : PairTape S z) :
    (𝔼 a, |𝔼 x, trueColumn S z Z a x|) ≤
      2 * (𝔼 a, |𝔼 x, pairedColumn S z Z a x|) +
      Real.sqrt (
        (𝔼 a, 𝔼 x, 𝔼 y, (fairColumn S z Z a x - fillColumn S z Z a pad x) *
          fairColumn S z Z a y) +
        (𝔼 a, 𝔼 x, 𝔼 y, (fillColumn S z Z a pad x - fairFill S z Z a pad x) *
          fairColumn S z Z a y)) := by
  have h : ∀ a, |𝔼 x, trueColumn S z Z a x| ≤
      2 * |𝔼 x, pairedColumn S z Z a x| + |𝔼 x, fairColumn S z Z a x| := by
    intro a
    have e := per_old S z Z a
    rw [sub_eq_iff_eq_add.mp e.symm]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
  have m := Finset.expect_le_expect (s := Finset.univ) (fun a _ ↦ h a)
  rw [Finset.expect_add_distrib, ← Finset.mul_expect] at m
  refine m.trans (add_le_add_right ?_ _)
  have k := abs_average (fun a ↦ 𝔼 x, fairColumn S z Z a x)
  simp_rw [square S z Z _ pad, Finset.expect_add_distrib] at k
  exact k

structure Visible (P : Suite) (b k : ℕ) where
  focus : P.PK
  root : P.PK
  tag : P.PK
  boxes : P.CT × P.CT
  choices : Bits b × Bits b
  tape : Bits k
  label : Bool

abbrev TrialTape (r : ℕ) :=
  Base S z r × Bits (bits z) × CoinTape S z × CoinTape S z × Bool × Bool

def render (p : (P z).PK) (x : TrialTape S z k) : Visible (P z) (bits z) k :=
  let ((f,m,q,v,ω),u,t₀,t₁,b,d) := x
  let c₀ := box S z m ((P z).share p (privateKey S z f)) t₀
  let c₁ := box S z m ((S.key z).symm v) t₁
  ⟨publicKey S z f, publicKey S z m, publicKey S z q,
    ordered b (c₀,c₁), ordered d (candidate S z m q,u), ω, b ^^ d⟩

def response {Q : Suite} {w l : ℕ} (Z : Read Q w l) (p : Q.PK) (s : Bits w)
    (x : Visible Q w l) : ℝ :=
  (if x.label then -1 else 1) * contrast (fun c y ↦ Z p s x.focus x.root x.tag c y x.tape)
    x.boxes x.choices

theorem product_average {A B : Type} [Fintype A] [Fintype B] (F : A × B → ℝ) :
    (𝔼 x, F x) = 𝔼 a, 𝔼 b, F (a,b) :=
  Finset.expect_product Finset.univ Finset.univ F

theorem source_average :
    (𝔼 e : TrialTape S z k, response Z (publicKey S z a) (S.e z (privateKey S z a))
      (render S z (publicKey S z a) e)) =
      𝔼 x, pairedColumn S z Z a x := by
  rw [product_average]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rcases x with ⟨f,m,q,v,ω⟩
  simp only [pairedColumn]
  rw [product_average]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  rw [product_average]
  refine Finset.expect_congr rfl fun t₀ _ ↦ ?_
  rw [product_average]
  refine Finset.expect_congr rfl fun t₁ _ ↦ ?_
  rw [product_average]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]

theorem coordinate {A : Type} [Fintype A] [Nonempty A] (i : I) (f : A → ℝ) :
    (𝔼 r : I → A, f (r i)) = 𝔼 x, f x := by
  have h := Fintype.expect_equiv (Equiv.funSplitAt i A)
    (fun r ↦ f (r i)) (fun x ↦ f x.1) (fun _ ↦ rfl)
  rw [product_average] at h
  simpa only [Fintype.expect_const] using h

theorem public_table [Nonempty I]
    (J : (P z).PK → (I → Visible (P z) (bits z) k) → ℝ)
    (bound : ∀ p s (x : I → Visible (P z) (bits z) k),
      |𝔼 i, response Z p s (x i)| ≤ J p x) :
    |𝔼 x, pairedColumn S z Z a x| ≤
      𝔼 r : I → TrialTape S z k, J (publicKey S z a) (fun i ↦
        render S z (publicKey S z a) (r i)) := by
  let read := fun e : TrialTape S z k ↦
    response Z (publicKey S z a) (S.e z (privateKey S z a)) (render S z (publicKey S z a) e)
  have h : (𝔼 r : I → TrialTape S z k, 𝔼 i, read (r i)) =
      𝔼 x, pairedColumn S z Z a x := by
    rw [Finset.expect_comm]
    simp_rw [coordinate, Fintype.expect_const]
    exact source_average S z Z a
  rw [← h]
  refine (Finset.abs_expect_le _ _).trans ?_
  exact Finset.expect_le_expect fun r _ ↦ bound _ (S.e z (privateKey S z a))
    (fun i ↦ render S z (publicKey S z a) (r i))

abbrev Extra :=
  Bits (bits z) × PairTape S z × PairTape S z × Bits (bits z)

def stage (k : ℕ) (j : ℕ) (p : (P z).PK) (x : TrialTape S z k) (e : Extra S z) :
    Visible (P z) (bits z) k :=
  let ((f,m,q,v,ω),u,t₀,t₁,b,d) := x
  let (w,m₀,m₁,r) := e
  let key := if j < 1 then (P z).share p (privateKey S z f) else (S.key z).symm w
  let c₀ := box S z (if j < 2 then m else m₀) key t₀
  let c₁ := box S z (if j < 3 then m else m₁) ((S.key z).symm v) t₁
  let y₀ := if j < 4 then candidate S z m q else r
  ⟨publicKey S z f, publicKey S z m, publicKey S z q,
    ordered b (c₀,c₁), ordered d (y₀,u), ω, b ^^ d⟩

theorem first (p : (P z).PK) (x : TrialTape S z k) (e : Extra S z) :
    stage S z k 0 p x e = render S z p x := by
  rcases x with ⟨⟨f,m,q,v,ω⟩,u,t₀,t₁,b,d⟩
  rcases e with ⟨w,m₀,m₁,r⟩
  rfl

variable {n : ℕ}

def rows (j l : ℕ) (p : (P z).PK)
    (x : Fin n → TrialTape S z k) (e : Fin n → Extra S z)
    (i : Fin n) : Visible (P z) (bits z) k :=
  stage S z k (if i.val < l then j+1 else j) p (x i) (e i)

theorem single (j l : ℕ) (p : (P z).PK)
    (x : Fin n → TrialTape S z k) (e : Fin n → Extra S z) (i : Fin n)
    (outside : i.val ≠ l) :
    rows S z j l p x e i = rows S z j (l+1) p x e i := by
  unfold rows
  simp only [show i.val < l + 1 ↔ i.val < l by omega]

variable (J : (P z).PK → (Fin n → Visible (P z) (bits z) k) → ℝ)

def law (j : ℕ) : ℝ :=
  𝔼 a : PairTape S z, 𝔼 x : Fin n → TrialTape S z k, 𝔼 e : Fin n → Extra S z,
    let p := publicKey S z a
    J p (fun i ↦ stage S z k j p (x i) (e i))

def partialLaw (j l : ℕ) : ℝ :=
  𝔼 a : PairTape S z, 𝔼 x : Fin n → TrialTape S z k, 𝔼 e : Fin n → Extra S z,
    let p := publicKey S z a
    J p (rows S z j l p x e)

def charge (j l : ℕ) : ℝ :=
  𝔼 a : PairTape S z, 𝔼 x : Fin n → TrialTape S z k, 𝔼 e : Fin n → Extra S z,
    let p := publicKey S z a
    J p (rows S z j l p x e) - J p (rows S z j (l+1) p x e)

theorem component (j : ℕ) :
    (∑ l ∈ Finset.range n, charge S z J j l) =
      law S z J j - law S z J (j+1) := by
  have step : ∀ l, charge S z J j l = partialLaw S z J j l - partialLaw S z J j (l+1) := by
    intro l
    simp only [charge, partialLaw, Finset.expect_sub_distrib]
  have init : partialLaw S z J j 0 = law S z J j := by
    unfold partialLaw law rows
    simp
  have last : partialLaw S z J j n = law S z J (j+1) := by
    unfold partialLaw law rows
    simp
  simp_rw [step]
  rw [Finset.sum_range_sub', init, last]

theorem four :
    law S z J 0 = law S z J 4 +
      ∑ j ∈ Finset.range 4, ∑ l ∈ Finset.range n, charge S z J j l := by
  simp_rw [component]
  rw [Finset.sum_range_sub']
  ring

theorem transfer [NeZero n]
    (bound : ∀ p s (x : Fin n → Visible (P z) (bits z) k),
      |𝔼 i, response Z p s (x i)| ≤ J p x) :
    (𝔼 a, |𝔼 x, pairedColumn S z Z a x|) ≤ law S z J 4 +
      ∑ j ∈ Finset.range 4, ∑ l ∈ Finset.range n, charge S z J j l := by
  rw [← four]
  unfold law
  simp only [first, Fintype.expect_const]
  exact Finset.expect_le_expect fun a _ ↦ public_table S z Z a J bound

theorem scalar [NeZero n] (pad : PairTape S z)
    (bound : ∀ p s (x : Fin n → Visible (P z) (bits z) k),
      |𝔼 i, response Z p s (x i)| ≤ J p x) :
    (𝔼 a, |𝔼 x, trueColumn S z Z a x|) ≤
      2 * (law S z J 4 + ∑ j ∈ Finset.range 4, ∑ l ∈ Finset.range n, charge S z J j l) +
      Real.sqrt (
        (𝔼 a, 𝔼 x, 𝔼 y, (fairColumn S z Z a x - fillColumn S z Z a pad x) *
          fairColumn S z Z a y) +
        (𝔼 a, 𝔼 x, 𝔼 y, (fillColumn S z Z a pad x - fairFill S z Z a pad x) *
          fairColumn S z Z a y)) := by
  exact (aggregate S z Z pad).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (transfer S z Z J bound) zero_le_two) _)

abbrev Wrapped := Bits (bits z) × PairTape S z × CoinTape S z

local instance wrappedFinite : Fintype (Wrapped S z) :=
  inferInstanceAs (Fintype (Bits (bits z) × PairTape S z × CoinTape S z))

abbrev Untagged (r : ℕ) := PairTape S z × PairTape S z × PairTape S z × Bits r ×
  (Wrapped S z × Wrapped S z) × (Bits (bits z) × Bits (bits z)) × Bool

local instance untaggedFinite (r : ℕ) : Fintype (Untagged S z r) :=
  inferInstanceAs (Fintype (PairTape S z × PairTape S z × PairTape S z × Bits r ×
    (Wrapped S z × Wrapped S z) × (Bits (bits z) × Bits (bits z)) × Bool))

def splitColumn (k : ℕ) : TrialTape S z k × Extra S z ≃ Untagged S z k × Bool where
  toFun x :=
    let (((f,m,q,v,ω),u,t₀,t₁,b,d),w,m₀,m₁,r) := x
    let boxes := ordered b ((w,m₀,t₀),(v,m₁,t₁))
    let choices := ordered d (r,u)
    ((f,m,q,ω,boxes,choices,b),b ^^ d)
  invFun x :=
    let ((f,m,q,ω,boxes,choices,b),s) := x
    let d := b ^^ s
    let ((w,m₀,t₀),v,m₁,t₁) := ordered b boxes
    let (r,u) := ordered d choices
    (((f,m,q,v,ω),u,t₀,t₁,b,d),w,m₀,m₁,r)
  left_inv x := by
    rcases x with ⟨⟨⟨f,m,q,v,ω⟩,u,t₀,t₁,b,d⟩,w,m₀,m₁,r⟩
    cases b <;> cases d <;> rfl
  right_inv x := by
    rcases x with ⟨⟨f,m,q,ω,⟨⟨w,m₀,t₀⟩,v,m₁,t₁⟩,⟨r,u⟩,b⟩,s⟩
    cases b <;> cases s <;> rfl

def wrappedBox (x : Wrapped S z) : (P z).CT :=
  box S z x.2.1 ((S.key z).symm x.1) x.2.2

def ideal (x : Untagged S z k) (s : Bool) : Visible (P z) (bits z) k :=
  let (f,m,q,ω,boxes,choices,_) := x
  ⟨publicKey S z f, publicKey S z m, publicKey S z q,
    (wrappedBox S z boxes.1, wrappedBox S z boxes.2), choices, ω, s⟩

theorem split_spec (p : (P z).PK) (x : TrialTape S z k) (e : Extra S z) :
    stage S z k 4 p x e =
    ideal S z (splitColumn S z k (x,e)).1 (splitColumn S z k (x,e)).2 := by
  rcases x with ⟨⟨f,m,q,v,ω⟩,u,t₀,t₁,b,d⟩
  rcases e with ⟨w,m₀,m₁,r⟩
  cases b <;> cases d <;> rfl

def splitTable (k n : ℕ) :
    ((Fin n → TrialTape S z k) × (Fin n → Extra S z)) ≃
      (Fin n → Untagged S z k) × (Fin n → Bool) :=
  let before := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ TrialTape S z k)
    (fun _ ↦ Extra S z)
  let change := Equiv.arrowCongr (Equiv.refl (Fin n)) (splitColumn S z k)
  let after := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Untagged S z k)
    (fun _ ↦ Bool)
  before.symm.trans (change.trans after)

theorem ideal_law :
    law S z J 4 =
      𝔼 a : PairTape S z, 𝔼 x : Fin n → Untagged S z k, 𝔼 s : Fin n → Bool,
        J (publicKey S z a) (fun i ↦ ideal S z (x i) (s i)) := by
  unfold law
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  let _ : Fintype (Fin n → TrialTape S z k) := inferInstance
  let _ : Fintype (Fin n → Extra S z) := inferInstance
  let F := fun t : (Fin n → TrialTape S z k) × (Fin n → Extra S z) ↦
    J (publicKey S z a) fun i ↦ stage S z k 4 (publicKey S z a) (t.1 i) (t.2 i)
  let G := fun t : (Fin n → Untagged S z k) × (Fin n → Bool) ↦
    J (publicKey S z a) fun i ↦ ideal S z (t.1 i) (t.2 i)
  rw [← product_average F, ← product_average G]
  refine Fintype.expect_equiv (splitTable S z k n) _ _ (fun t ↦ ?_)
  exact congrArg (J (publicKey S z a)) (funext fun i ↦
    split_spec S z (publicKey S z a) (t.1 i) (t.2 i))

end

end BeeKEM.Research.FreshProbability.Experiment

#print axioms BeeKEM.Research.FreshProbability.Experiment.scalar
#print axioms BeeKEM.Research.FreshProbability.Experiment.ideal_law
#print axioms BeeKEM.Research.FreshProbability.Experiment.single
