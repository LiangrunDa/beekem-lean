import Proofs.BeeKEM.Security.IdealSecret
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proofs.BeeKEM.Security.ActualRow
open IdealSecret Finset
open scoped BigOperators
noncomputable section

variable {b : ℕ}

def shift (d x : Bits b) : Bits b := fun i => Bool.xor (d i) (x i)

@[simp] theorem twice (d x : Bits b) : shift d (shift d x) = x := by
  funext i
  simp only [shift]
  cases d i <;> cases x i <;> rfl

def perm (d : Bits b) : Equiv.Perm (Bits b) :=
  ⟨shift d, shift d, twice d, twice d⟩

theorem shift_expect (d : Bits b) (g : Bits b → ℝ) :
    (𝔼 x, g (shift d x)) = 𝔼 x, g x :=
  Fintype.expect_equiv (perm d) _ _ (fun _ => rfl)

def places (d : Bits b) := univ.filter (fun i => d i = true)

theorem empty_shift {d : Bits b} (h : ¬(places d).Nonempty) (x : Bits b) :
    shift d x = x := by
  funext i
  have hn : d i ≠ true := fun hi => h ⟨i, by simp [places, hi]⟩
  simp [shift, Bool.eq_false_iff.mpr hn]

def flag (d x : Bits b) : Bool :=
  if h : (places d).Nonempty then x ((places d).min' h) else false

theorem flip_flag {d : Bits b} (h : (places d).Nonempty) (x : Bits b) :
    flag d (shift d x) = !(flag d x) := by
  have hi := (mem_filter.mp ((places d).min'_mem h)).2
  simp [flag, h, shift, hi]

def polarity (d x : Bits b) : ℝ :=
  if (places d).Nonempty then if flag d x then -1 else 1 else 0

theorem flip_polarity (d x : Bits b) :
    polarity d (shift d x) = -polarity d x := by
  by_cases h : (places d).Nonempty
  · simp only [polarity, h, ite_true, flip_flag h]
    cases flag d x <;> simp
  · simp [polarity, h]

def arm (d x : Bits b) (i : Bool) : Bits b := if flag d x = i then x else shift d x

theorem same_arm (d x : Bits b) (i : Bool) : arm d (shift d x) i = arm d x i := by
  by_cases h : (places d).Nonempty
  · simp only [arm, flip_flag h, twice]
    cases flag d x <;> cases i <;> rfl
  · rw [empty_shift h]

theorem centered (d : Bits b) (g : (Bool → Bits b) → ℝ) :
    (𝔼 x, polarity d x * g (arm d x)) = 0 := by
  let f := fun x => polarity d x * g (arm d x)
  have eq : (𝔼 x, f x) = -(𝔼 x, f x) := by
    calc
      _ = (𝔼 x, f (shift d x)) := (shift_expect d f).symm
      _ = 𝔼 x, -f x := by
        apply expect_congr rfl
        intro i _
        have ha : arm d (shift d i) = arm d i := funext (same_arm d i)
        simp [f, flip_polarity, ha]
      _ = _ := expect_neg_distrib _ _
  change (𝔼 x, f x) = 0
  linarith

theorem oriented (d x : Bits b) (g : Bits b → ℝ) :
    g x - g (shift d x) = polarity d x * (g (arm d x false) - g (arm d x true)) := by
  by_cases h : (places d).Nonempty
  · simp only [arm, polarity, h, ite_true]
    cases flag d x <;> simp
  · simp [polarity, h, empty_shift h]

def face (g : Bits b → Bits b → ℝ) (d x e y : Bits b) : ℝ :=
  (g (arm d x false) (arm e y false) - g (arm d x false) (arm e y true) -
   g (arm d x true) (arm e y false) + g (arm d x true) (arm e y true)) / 2

theorem signed (g : Bits b → Bits b → ℝ) (d x e y : Bits b) :
    g x y - g x (shift e y) - (g (shift d x) y - g (shift d x) (shift e y)) =
    2 * polarity d x * polarity e y * face g d x e y := by
  rw [oriented d x (fun k => g k y - g k (shift e y))]
  rw [oriented e y (g (arm d x false)), oriented e y (g (arm d x true))]
  unfold face
  ring

variable {I : Type} [Fintype I] [LinearOrder I] {P : Suite}

structure Row (P : Suite) (b : ℕ) (I : Type) where
  keys : Keys P
  code : P.DK ≃ Bits b
  label : P.PK
  depth : ℕ
  path : ℕ → P.PK
  stage : I → Fin depth
  peer : I → P.PK
  fill : P.SK
  coins : I → P.Coins
  read : (I → P.CT) → Bits b → Bool

namespace Row

variable (R : Row P b I)

def same (i : I) := univ.filter fun j => R.stage j = R.stage i ∧ R.peer j = R.peer i

omit [LinearOrder I] in
theorem self (i : I) : i ∈ R.same i := by simp [same]

def rep (i : I) := (R.same i).min' ⟨i, R.self i⟩

theorem rep_info (i : I) :
    R.stage (R.rep i) = R.stage i ∧ R.peer (R.rep i) = R.peer i :=
  (mem_filter.mp ((R.same i).min'_mem ⟨i, R.self i⟩)).2

theorem rep_eq (i j : I) (hl : R.stage i = R.stage j) (hp : R.peer i = R.peer j) :
    R.rep i = R.rep j := by
  have eq : R.same i = R.same j := by simp [same, hl, hp]
  unfold rep
  apply le_antisymm
  · apply min'_le
    rw [eq]
    exact min'_mem _ _
  · apply min'_le
    rw [← eq]
    exact min'_mem _ _

@[simp] theorem rep_rep (i : I) : R.rep (R.rep i) = R.rep i :=
  R.rep_eq _ _ (R.rep_info i).1 (R.rep_info i).2

def secret (i : I) : P.SK := R.keys.sk (R.path ((R.stage i).val + 1))

def actual (i : I) : Bits b :=
  R.code (P.share (R.peer i) (R.keys.sk (R.path (R.stage i).val)))

def root : Bits b := R.code (P.share R.label (R.keys.sk (R.path R.depth)))

def packCT (i : I) (k : Bits b) (m : P.SK) : P.CT :=
  P.enc (R.code.symm k) m (R.coins i)

def bit (x : Bool) : ℝ := if x then 1 else 0

def score (c : I → P.CT) (y : Bits b) : ℝ := bit (R.read (fun i => c (R.rep i)) y)

def honest (i : I) := R.packCT i (R.actual i) (R.secret i)

theorem honest_at (i : I) : R.honest (R.rep i) =
    P.enc (P.share (R.peer i) (R.keys.sk (R.path (R.stage i).val)))
      (R.keys.sk (R.path ((R.stage i).val + 1))) (R.coins (R.rep i)) := by
  simp only [honest, packCT, actual, secret, (R.rep_info i).1, (R.rep_info i).2,
    Equiv.symm_apply_apply]

def uniform (d : I → Bits b) (i : I) := shift (d i) (R.actual i)

def table (d : I → Bits b) (s : Finset I) (i : I) :=
  if i ∈ s then R.packCT i (R.uniform d i) R.fill else R.honest i

def diff (e : Bits b) (c : I → P.CT) :=
  R.score c R.root - R.score c (shift e R.root)

def localScore (d : I → Bits b) (s : Finset I) (i : I) (k y : Bits b) :=
  R.score (Function.update (R.table d s) i (R.packCT i k (R.secret i))) y

def cpa (d : I → Bits b) (e : Bits b) (s : Finset I) (i : I) :=
  R.diff e (Function.update (R.table d s) i (R.packCT i (R.uniform d i) (R.secret i))) -
  R.diff e (R.table d (insert i s))

def mixed (d : I → Bits b) (e : Bits b) (s : Finset I) (i : I) :=
  polarity (d i) (R.actual i) * polarity e R.root *
    face (R.localScore d s i) (d i) (R.actual i) e R.root

omit [Fintype I] in
theorem insert_eq (d : I → Bits b) (s : Finset I) (i : I) :
    R.table d (insert i s) =
    Function.update (R.table d s) i (R.packCT i (R.uniform d i) R.fill) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [table]
  · simp [table, h]

theorem one_step (d : I → Bits b) (e : Bits b) (s : Finset I) (i : I) (hi : i ∉ s) :
    R.diff e (R.table d s) =
    R.diff e (R.table d (insert i s)) + R.cpa d e s i + 2 * R.mixed d e s i := by
  have h := signed (R.localScore d s i) (d i) (R.actual i) e R.root
  have keep :
      Function.update (R.table d s) i (R.packCT i (R.actual i) (R.secret i)) =
      R.table d s := by
    funext j
    by_cases hx : j = i
    · subst j
      simp [table, hi, honest]
    · simp [hx]
  simp only [localScore, keep] at h
  unfold cpa diff mixed uniform
  linarith only [h]

theorem skip (i : I) (hi : R.rep i ≠ i) (c : I → P.CT) (v : P.CT) (y : Bits b) :
    R.score (Function.update c i v) y = R.score c y := by
  have h : ∀ j, R.rep j ≠ i := by
    intro j hj
    exact hi (hj ▸ R.rep_rep j)
  simp only [score, Function.update_of_ne (h _)]

theorem redundant (d : I → Bits b) (e : Bits b) (s : Finset I) (i : I)
    (hi : R.rep i ≠ i) : R.cpa d e s i = 0 ∧ R.mixed d e s i = 0 := by
  simp only [cpa, insert_eq, diff, mixed, face, localScore, R.skip i hi]
  constructor <;> ring

def scan (v : Finset I → I → ℝ) (s : Finset I) : List I → ℝ
  | [] => 0
  | i :: xs => v s i + scan v (insert i s) xs

theorem telescope (d : I → Bits b) (e : Bits b) (s : Finset I) (xs : List I)
    (nd : xs.Nodup) (fresh : ∀ i ∈ xs, i ∉ s) :
    R.diff e (R.table d s) = R.diff e (R.table d (s ∪ xs.toFinset)) +
      scan (R.cpa d e) s xs + 2 * scan (R.mixed d e) s xs := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons i xs ih =>
    obtain ⟨h, hn⟩ := List.nodup_cons.mp nd
    have hf : ∀ j ∈ xs, j ∉ insert i s := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact h hj
      simp [hji, fresh j (List.mem_cons_of_mem _ hj)]
    rw [R.one_step d e s i (fresh i (by simp)), ih _ hn hf]
    have hu : insert i s ∪ xs.toFinset = s ∪ (i :: xs).toFinset := by
      ext j
      simp
    simp only [hu, scan]
    ring

theorem all_positions (d : I → Bits b) (e : Bits b) (xs : List I) (nd : xs.Nodup)
    (cover : xs.toFinset = univ) :
    R.diff e R.honest = R.diff e (R.table d univ) +
      scan (R.cpa d e) ∅ xs + 2 * scan (R.mixed d e) ∅ xs := by
  have h : R.table d ∅ = R.honest := by funext i; simp [table]
  simpa only [h, cover, empty_union] using R.telescope d e ∅ xs nd (by simp)

theorem shift_right (x d : Bits b) : shift d x = shift x d := by
  funext i
  simp only [shift]
  cases d i <;> cases x i <;> rfl

omit [Fintype I] [LinearOrder I] in
theorem uniform_twice (d : I → Bits b) : R.uniform (R.uniform d) = d := by
  funext i
  change shift (shift _ _) _ = _
  rw [shift_right _ (shift _ _), shift_right _ (d i), twice]

def uniformPerm : Equiv.Perm (I → Bits b) :=
  ⟨R.uniform, R.uniform, R.uniform_twice, R.uniform_twice⟩

theorem uniform_law (g : (I → Bits b) → ℝ) :
    (𝔼 d, g (R.uniform d)) = 𝔼 u, g u :=
  Fintype.expect_equiv R.uniformPerm _ _ (fun _ => rfl)

def gap (c : I → P.CT) := R.score c R.root - 𝔼 y, R.score c y

theorem diff_law (c : I → P.CT) : (𝔼 e, R.diff e c) = R.gap c := by
  unfold diff gap
  rw [expect_sub_distrib, Fintype.expect_const]
  congr 1
  refine Fintype.expect_equiv (perm R.root) _ _ (fun e => ?_)
  rw [shift_right R.root e]
  rfl

def filled (u : I → Bits b) (i : I) := R.packCT i (u i) R.fill

theorem filled_law :
    (𝔼 d, 𝔼 e, R.diff e (R.table d univ)) = 𝔼 u, R.gap (R.filled u) := by
  have hh (d : I → Bits b) : R.table d univ = R.filled (R.uniform d) := by
    funext i
    simp [table, filled]
  simp_rw [diff_law, hh]
  exact R.uniform_law (fun u => R.gap (R.filled u))

theorem exact_gap (xs : List I) (nd : xs.Nodup) (cover : xs.toFinset = univ) :
    R.gap R.honest = (𝔼 u, R.gap (R.filled u)) +
      (𝔼 d, 𝔼 e, scan (R.cpa d e) ∅ xs) +
      2 * (𝔼 d, 𝔼 e, scan (R.mixed d e) ∅ xs) := by
  calc
    _ = 𝔼 _d : I → Bits b, 𝔼 e, R.diff e R.honest := by
      simp only [R.diff_law, Fintype.expect_const]
    _ = 𝔼 d, 𝔼 e, (R.diff e (R.table d univ) + scan (R.cpa d e) ∅ xs +
        2 * scan (R.mixed d e) ∅ xs) := by
      exact expect_congr rfl (fun d _ => expect_congr rfl (fun e _ =>
        R.all_positions d e xs nd cover))
    _ = _ := by
      simp only [expect_add_distrib, ← mul_expect, R.filled_law]

def before (xs : List I) (i : I) := (xs.takeWhile (· != i)).toFinset

omit [Fintype I] in
theorem scan_sum (v : Finset I → I → ℝ) (s : Finset I) (xs : List I) (nd : xs.Nodup) :
    scan v s xs = ∑ i ∈ xs.toFinset, v (s ∪ before xs i) i := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp nd
    rw [scan, ih _ hn, List.toFinset_cons, sum_insert (by simpa using hi)]
    have h : before (i :: xs) i = ∅ := by simp [before]
    rw [h, union_empty]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := by rintro rfl; exact hi (List.mem_toFinset.mp hj)
    have hh : before (i :: xs) j = insert i (before xs j) := by simp [before, hne]
    rw [hh, insert_union, union_insert]

theorem scan_average (v : Finset I → I → ℝ) (xs : List I)
    (nd : xs.Nodup) (cover : xs.toFinset = univ) :
    scan v ∅ xs = Fintype.card I * 𝔼 i, v (before xs i) i := by
  rw [scan_sum v ∅ xs nd, cover, Fintype.card_mul_expect]
  simp

theorem bit_range (x : Bool) : 0 ≤ bit x ∧ bit x ≤ 1 := by
  cases x <;> simp [bit]

theorem face_bound (d : I → Bits b) (e : Bits b) (s : Finset I) (i : I) :
    |face (R.localScore d s i) (d i) (R.actual i) e R.root| ≤ 1 := by
  let g := fun (u v : Bool) =>
    R.localScore d s i (arm (d i) (R.actual i) u) (arm e R.root v)
  have hg (u v : Bool) : 0 ≤ g u v ∧ g u v ≤ 1 := bit_range _
  change |(g false false - g false true - g true false + g true true) / 2| ≤ 1
  rw [abs_le]
  constructor <;> linarith [hg false false, hg false true, hg true false, hg true true]

theorem selected (xs : List I) (nd : xs.Nodup) (cover : xs.toFinset = univ) :
    R.gap R.honest = (𝔼 u, R.gap (R.filled u)) +
      Fintype.card I * (𝔼 d, 𝔼 e, 𝔼 i, R.cpa d e (before xs i) i) +
      2 * Fintype.card I * (𝔼 d, 𝔼 e, 𝔼 i, R.mixed d e (before xs i) i) := by
  rw [R.exact_gap xs nd cover]
  simp only [fun v => scan_average v xs nd cover, ← mul_expect, mul_assoc]

theorem width_zero (A : Row P 0 I) (c : I → P.CT) : A.gap c = 0 := by
  have h (y : Bits 0) : A.score c y = A.score c A.root :=
    congrArg (A.score c) (Subsingleton.elim _ _)
  unfold gap
  rw [show (𝔼 y, A.score c y) = A.score c A.root from
      (expect_congr rfl (fun y _ => h y)).trans (Fintype.expect_const _)]
  exact sub_self _

def prior (s : Finset I) (u : I → Bits b) (j : I) :=
  if j ∈ s then shift (R.actual j) (u j) else u j

omit [Fintype I] in
theorem prior_twice (s : Finset I) (u : I → Bits b) :
    R.prior s (R.prior s u) = u := by
  funext j
  by_cases h : j ∈ s <;> simp [prior, h]

def priorPerm (s : Finset I) : Equiv.Perm (I → Bits b) :=
  ⟨R.prior s, R.prior s, R.prior_twice s, R.prior_twice s⟩

def direct (u : I → Bits b) (s : Finset I) (j : I) :=
  if j ∈ s then R.filled u j else R.honest j

omit [Fintype I] in
theorem table_prior (u : I → Bits b) (s : Finset I) :
    R.table (R.prior s u) s = R.direct u s := by
  funext j
  by_cases h : j ∈ s
  · simp only [table, direct, h, ite_true, filled, uniform, prior]
    rw [shift_right _ (shift _ _), twice]
  · simp [table, direct, h]

def directFace (u : I → Bits b) (e : Bits b) (s : Finset I) (i : I) :=
  polarity (u i) (R.actual i) * polarity e R.root *
    face (fun k y => R.score (Function.update (R.direct u s) i
      (R.packCT i k (R.secret i))) y) (u i) (R.actual i) e R.root

omit [Fintype I] in
theorem fresh_before (xs : List I) (i : I) : i ∉ before xs i := by
  induction xs with
  | nil => simp [before]
  | cons j xs ih =>
    by_cases h : j = i
    · simp [before, h]
    · simpa [before, h, Ne.symm h] using ih

theorem prior_law (e : Bits b) (s : Finset I) (i : I) (hi : i ∉ s) :
    (𝔼 d, R.mixed d e s i) = 𝔼 u, R.directFace u e s i := by
  symm
  refine Fintype.expect_equiv (R.priorPerm s) _ _ ?_
  intro u
  change R.directFace u e s i = R.mixed (R.prior s u) e s i
  have hu : R.prior s u i = u i := by simp [prior, hi]
  simp only [mixed, directFace, face, localScore, R.table_prior, hu]

def directCPA (u : I → Bits b) (e : Bits b) (s : Finset I) (i : I) :=
  R.diff e (Function.update (R.direct u s) i (R.packCT i (u i) (R.secret i))) -
  R.diff e (Function.update (R.direct u s) i (R.packCT i (u i) R.fill))

theorem cpa_law (e : Bits b) (s : Finset I) (i : I) :
    (𝔼 d, R.cpa d e s i) = 𝔼 u, R.directCPA u e s i := by
  refine Fintype.expect_equiv R.uniformPerm _ _ ?_
  intro d
  change R.cpa d e s i = R.directCPA (R.uniform d) e s i
  have h : R.direct (R.uniform d) s = R.table d s := rfl
  rw [directCPA, h, cpa, insert_eq]

theorem reshuffle (f g : (I → Bits b) → Bits b → I → ℝ)
    (h : ∀ i e, (𝔼 d, f d e i) = 𝔼 u, g u e i) :
    (𝔼 d, 𝔼 e, 𝔼 i, f d e i) = 𝔼 i, 𝔼 e, 𝔼 u, g u e i := by
  rw [expect_comm]
  calc
    _ = 𝔼 e, 𝔼 i, 𝔼 d, f d e i := expect_congr rfl (fun _ _ => expect_comm _ _ _)
    _ = _ := by
      simp_rw [h]
      exact expect_comm _ _ _

theorem independent (xs : List I) (nd : xs.Nodup) (cover : xs.toFinset = univ) :
    R.gap R.honest = (𝔼 u, R.gap (R.filled u)) +
      Fintype.card I * (𝔼 i, 𝔼 e, 𝔼 u, R.directCPA u e (before xs i) i) +
      2 * Fintype.card I * (𝔼 i, 𝔼 e, 𝔼 u, R.directFace u e (before xs i) i) := by
  rw [R.selected xs nd cover]
  rw [reshuffle (fun d e i => R.cpa d e (before xs i) i)
      (fun u e i => R.directCPA u e (before xs i) i) (fun i e => R.cpa_law e _ i),
    reshuffle (fun d e i => R.mixed d e (before xs i) i)
      (fun u e i => R.directFace u e (before xs i) i)
      (fun i e => R.prior_law e _ i (fresh_before xs i))]

end Row
end
end Proofs.BeeKEM.Security.ActualRow
