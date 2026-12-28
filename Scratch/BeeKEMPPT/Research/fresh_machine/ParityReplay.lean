module

public import Proofs.BeeKEM.PPT.Scalar.Observation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.ParityReplay

open Finset IdealSecret
open scoped BigOperators

variable {n : ℕ}

abbrev Plan := List Bool → Bool

def joint (send L R : Plan) : Plan := fun s => if send s then L s else R s

def trueWord (p : Plan) : (n : ℕ) → List Bool → Bits n
  | 0, _ => Fin.elim0
  | n+1, s => Fin.cons (p s) (trueWord p n (p s :: s))

def replay (mine say guess : Plan) : (n : ℕ) → List Bool → Bits n → Bits n
  | 0, _, _ => Fin.elim0
  | n+1, s, e =>
    let b := if mine s then say s else guess s ^^ e 0
    Fin.cons b (replay mine say guess n (b :: s) (Fin.tail e))

def fixes (mine guess actual : Plan) : (n : ℕ) → List Bool → Bits n
  | 0, _ => Fin.elim0
  | n+1, s =>
    Fin.cons (if mine s then false else guess s ^^ actual s)
      (fixes mine guess actual n (actual s :: s))

theorem fixed (mine say guess actual : Plan) (agrees : ∀ s, mine s → say s = actual s)
    (n : ℕ) (s : List Bool) :
    replay mine say guess n s (fixes mine guess actual n s) = trueWord actual n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have bit : (if mine s then say s else
        guess s ^^ (if mine s then false else guess s ^^ actual s)) = actual s := by
      cases h : mine s
      · simp
      · simp [agrees s h]
    simp only [replay, fixes, Fin.cons_zero, Fin.tail_cons, bit, ih, trueWord]

theorem unique (send L R g h : Plan) (n : ℕ) (s : List Bool) (a b : Bits n)
    (eq : replay send L g n s a = replay (fun t => !(send t)) R h n s b) :
    replay send L g n s a = trueWord (joint send L R) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [replay, Fin.cons_inj] at eq
    simp only [replay, trueWord, Fin.cons_inj]
    cases e : send s
    · simp only [e, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at eq
      simp only [joint, e, Bool.false_eq_true, ite_false, eq.1, true_and]
      rw [eq.1] at eq
      exact ih _ _ _ eq.2
    · simp only [e, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at eq
      simp only [joint, e, ite_true, true_and]
      have q := eq.2
      rw [← eq.1] at q
      exact ih _ _ _ q

def phase (x y : Bool) : ℝ := if x && y then -1 else 1

def tag : (n : ℕ) → Bits n → Bits n → ℝ
  | 0, _, _ => 1
  | n+1, r, t => phase (r 0) (t 0) * tag n (Fin.tail r) (Fin.tail t)

theorem phase_avg (x y : Bool) :
    (𝔼 i, phase i x * phase i y) = if x = y then 1 else 0 := by
  have e := Fintype.card_mul_expect (fun i => phase i x * phase i y)
  rw [Fintype.sum_bool, Fintype.card_bool] at e
  cases x <;> cases y <;> norm_num [phase] at e ⊢ <;> linarith

theorem orthogonal (n : ℕ) (v w : Bits n) :
    (𝔼 r, tag n r v * tag n r w) = if v = w then 1 else 0 := by
  induction n with
  | zero =>
    have e : v = w := funext fun i => Fin.elim0 i
    simp [tag, e]
  | succ n ih =>
    let f := fun r => tag (n+1) r v * tag (n+1) r w
    let j : Bool × Bits n ≃ Bits (n+1) := Fin.consEquiv (fun _ => Bool)
    refine (Fintype.expect_equiv j (f ∘ j) f (fun _ => rfl)).symm.trans ?_
    rw [uniform_product]
    have eq (i : Bool) (t : Bits n) :
        (f ∘ j) (i,t) = (phase i (v 0) * phase i (w 0)) *
          (tag n t (Fin.tail v) * tag n t (Fin.tail w)) := by
      simp only [f, j, Function.comp_apply, Fin.consEquiv_apply, tag, Fin.cons_zero, Fin.tail_cons]
      ring
    simp_rw [eq, ← mul_expect, ih, ← expect_mul, phase_avg]
    have e : v = w ↔ v 0 = w 0 ∧ Fin.tail v = Fin.tail w := by
      simpa only [Fin.cons_self_tail] using
        (Fin.cons_inj (x₀ := v 0) (y₀ := w 0) (x := Fin.tail v) (y := Fin.tail w))
    simp only [e]
    split_ifs <;> simp_all

def value (A : Finset (Bits n)) (u : Bits n → ℝ) (r : Bits n) : ℝ :=
  ∑ t ∈ A, u t * tag n r t

theorem paired (A B : Finset (Bits n)) (u v : Bits n → ℝ) :
    (𝔼 r, value A u r * value B v r) = ∑ t ∈ A ∩ B, u t * v t := by
  have single (s t : Bits n) :
      (𝔼 r, u s * tag n r s * (v t * tag n r t)) =
        if s = t then u s * v t else 0 := by
    have factor (r : Bits n) : u s * tag n r s * (v t * tag n r t) =
        u s * v t * (tag n r s * tag n r t) := by ring
    simp_rw [factor, ← mul_expect, orthogonal]
    split <;> simp
  unfold value
  simp_rw [sum_mul_sum, expect_sum_comm, single]
  rw [← filter_mem_eq_inter, sum_filter]
  exact sum_congr rfl fun s _ => by simp

def guesses (mine say guess : Plan) (s : List Bool) (S : Finset (Bits n)) :=
  S.image (replay mine say guess n s)

theorem size (mine say guess : Plan) (s : List Bool) (S : Finset (Bits n)) :
    #(guesses mine say guess s S) ≤ #S := card_image_le

theorem hit (mine say guess actual : Plan) (s : List Bool) (S : Finset (Bits n))
    (agrees : ∀ t, mine t → say t = actual t)
    (ok : fixes mine guess actual n s ∈ S) :
    trueWord actual n s ∈ guesses mine say guess s S :=
  mem_image.mpr ⟨_,ok,fixed mine say guess actual agrees n s⟩

theorem common (send L R g h : Plan) (s : List Bool) (S T : Finset (Bits n)) :
    guesses send L g s S ∩ guesses (fun t => !(send t)) R h s T ⊆
      {trueWord (joint send L R) n s} := by
  intro t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_inter.mp ht).1
  obtain ⟨b,_,he⟩ := mem_image.mp (mem_inter.mp ht).2
  exact mem_singleton.mpr (unique send L R g h n s a b he.symm)

theorem exact_cover (send L R g h : Plan) (s : List Bool)
    (S T : Finset (Bits n)) (u v : Bits n → ℝ) :
    let word := trueWord (joint send L R) n s
    let A := guesses send L g s S
    let B := guesses (fun t => !(send t)) R h s T
    (𝔼 r, value A u r * value B v r) =
      if word ∈ A ∩ B then u word * v word else 0 := by
  intro word A B
  rw [paired]
  have sub : A ∩ B ⊆ {word} := common send L R g h s S T
  by_cases e : word ∈ A ∩ B
  · have eq : A ∩ B = {word} := Subset.antisymm sub (singleton_subset_iff.mpr e)
    rw [ite_eq_left e, eq, sum_singleton]
  · have eq : A ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
      obtain rfl := mem_singleton.mp (sub ht)
      exact e ht
    rw [ite_eq_right e, eq, sum_empty]

theorem corrected (send L R g h : Plan) (s : List Bool)
    (S T : Finset (Bits n)) (u v : Bits n → ℝ)
    (hs : fixes send g (joint send L R) n s ∈ S)
    (ht : fixes (fun t => !(send t)) h (joint send L R) n s ∈ T) :
    let word := trueWord (joint send L R) n s
    let A := guesses send L g s S
    let B := guesses (fun t => !(send t)) R h s T
    (𝔼 r, value A u r * value B v r) = u word * v word := by
  intro word A B
  have a : word ∈ A := hit _ _ _ _ _ _ (fun t e => by simp [joint, e]) hs
  have b : word ∈ B := hit _ _ _ _ _ _ (fun t e => by
    change (!send t) = true at e
    simp only [Bool.not_eq_true'] at e
    simp [joint,e]) ht
  exact (exact_cover send L R g h s S T u v).trans (ite_eq_left (mem_inter.mpr ⟨a,b⟩))

theorem tag_abs (n : ℕ) (r t : Bits n) : |tag n r t| = 1 := by
  induction n with
  | zero => simp [tag]
  | succ n ih =>
    rw [tag, abs_mul, ih, mul_one]
    unfold phase
    split <;> simp

theorem bounded (mine say guess : Plan) (s : List Bool) (S : Finset (Bits n))
    (u : Bits n → ℝ) (hu : ∀ t, |u t| ≤ 1) (r : Bits n) :
    |value (guesses mine say guess s S) u r| ≤ (#S : ℝ) := by
  let A := guesses mine say guess s S
  calc
    _ ≤ ∑ t ∈ A, |u t * tag n r t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ A, (1 : ℝ) := sum_le_sum fun t _ => by
      rw [abs_mul, tag_abs, mul_one]
      exact hu t
    _ ≤ (#S : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (size mine say guess s S)

def after (p : Plan) : ℕ → List Bool → List Bool
  | 0, s => s
  | n+1, s => after p n (p s :: s)

def importWord (s : List Bool) (t : Bits n) := (List.ofFn t).reverse ++ s

theorem word_after (p : Plan) (n : ℕ) (s : List Bool) :
    importWord s (trueWord p n s) = after p n s := by
  induction n generalizing s with
  | zero => simp [after,importWord]
  | succ n ih =>
    rw [after, ← ih]
    simp [importWord,trueWord,List.ofFn_succ]

def forecast (p : Plan) (out : List Bool → ℝ) (k : ℕ) (s : List Bool) : ℝ :=
  out (after p k s)

def pivot (send L R g : Plan) (out : List Bool → ℝ) (k : ℕ) (s : List Bool) : ℝ :=
  forecast (joint send L g) out k (joint send L R s :: s) -
    forecast (joint send L g) out k (joint send L g s :: s)

theorem pivot_ne (send L R g : Plan) (out : List Bool → ℝ) (k : ℕ) (s : List Bool)
    (h : pivot send L R g out k s ≠ 0) :
    send s = false ∧ R s ≠ g s ∧
      forecast (joint send L g) out k (true :: s) ≠
      forecast (joint send L g) out k (false :: s) := by
  unfold pivot at h
  cases he : send s <;> cases hr : R s <;> cases hg : g s <;>
    simp [joint, he, hr, hg, sub_ne_zero] at h ⊢
  · exact Ne.symm h
  · exact h

theorem telescope (send L R g : Plan) (out : List Bool → ℝ) (n : ℕ) (s : List Bool) :
    forecast (joint send L R) out n s - forecast (joint send L g) out n s =
      ∑ t ∈ range n, pivot send L R g out (n-1-t) (after (joint send L R) t s) := by
  induction n generalizing s with
  | zero => simp [forecast,after]
  | succ n ih =>
    rw [sum_range_succ']
    have sub (t : ℕ) : n-(t+1) = n-1-t := by omega
    simp only [after, Nat.add_sub_cancel, Nat.sub_zero]
    have replaceSum : (∑ k ∈ range n, pivot send L R g out (n - (k+1))
        (after (joint send L R) k (joint send L R s :: s))) =
        ∑ k ∈ range n, pivot send L R g out (n-1-k)
          (after (joint send L R) k (joint send L R s :: s)) :=
      sum_congr rfl fun k _ => by rw [sub k]
    rw [replaceSum]
    rw [← ih]
    simp only [forecast, pivot, after]
    ring

def ask (send L g : Plan) (out : List Bool → ℝ) (k : ℕ) (b : Bool) (s : List Bool) : ℝ :=
  if send s then 0 else
    forecast (joint send L g) out k (b :: s) -
      forecast (joint send L g) out k (g s :: s)

def respond (R : Plan) (b : Bool) (s : List Bool) : ℝ := if R s = b then 1 else 0

theorem pivot_split (send L R g : Plan) (out : List Bool → ℝ) (k : ℕ) (s : List Bool) :
    (∑ b, ask send L g out k b s * respond R b s) = pivot send L R g out k s := by
  rw [Fintype.sum_bool]
  cases h : send s <;> cases e : R s <;> simp [ask,respond,pivot,joint,h,e]

def bill (send L R g h : Plan) (out : List Bool → ℝ) (s : List Bool) (k : ℕ)
    (S T : Finset (Bits n)) : ℝ :=
  ∑ b, 𝔼 r,
    value (guesses send L g s S) (ask send L g out k b ∘ importWord s) r *
    value (guesses (fun t => !(send t)) R h s T) (respond R b ∘ importWord s) r

def covered (send L R g h : Plan) (s : List Bool)
    (S T : Finset (Bits n)) : Bool :=
  decide (trueWord (joint send L R) n s ∈
    guesses send L g s S ∩ guesses (fun t => !(send t)) R h s T)

theorem bill_eq (send L R g h : Plan) (out : List Bool → ℝ) (s : List Bool) (k : ℕ)
    (S T : Finset (Bits n)) :
    bill send L R g h out s k S T = if covered send L R g h s S T then
      pivot send L R g out k (after (joint send L R) n s) else 0 := by
  unfold bill covered
  rw [← pivot_split]
  simp_rw [exact_cover, Function.comp_apply, word_after]
  split
  · rename_i e
    simp only [decide_eq_true_eq, ite_eq_left e]
  · rename_i e
    simp only [decide_eq_true_eq, ite_eq_right e, sum_const_zero]

theorem genuine (send L R g h : Plan) (out : List Bool → ℝ)
    (n : ℕ) (s : List Bool) (S T : (i : ℕ) → Finset (Bits i)) :
    forecast (joint send L R) out n s =
      forecast (joint send L g) out n s +
      (∑ i ∈ range n, bill send L R g h out s (n-1-i) (S i) (T i)) +
      ∑ i ∈ range n, if covered send L R g h s (S i) (T i) then 0
        else pivot send L R g out (n-1-i) (after (joint send L R) i s) := by
  rw [add_assoc, ← sum_add_distrib]
  have total := telescope send L R g out n s
  rw [_root_.add_comm]
  apply sub_eq_iff_eq_add.mp
  refine total.trans (sum_congr rfl fun i _ => ?_)
  rw [bill_eq]
  split <;> simp

theorem after_add (p : Plan) (a b : ℕ) (s : List Bool) :
    after p (a+b) s = after p b (after p a s) := by
  induction a generalizing s with
  | zero => simp [after]
  | succ a ih =>
    rw [Nat.succ_add, after, after]
    exact ih _

theorem stopped (send L R g h : Plan) (out : List Bool → ℝ)
    (a b : ℕ) (s : List Bool) (S T : (i : ℕ) → Finset (Bits i))
    (cutoff : ∀ i < a+b, covered send L R g h s (S i) (T i) = true ↔ i < a) :
    (∑ i ∈ range (a+b), if covered send L R g h s (S i) (T i) then 0
      else pivot send L R g out (a+b-1-i) (after (joint send L R) i s)) =
    forecast (joint send L R) out (a+b) s -
      forecast (joint send L g) out b (after (joint send L R) a s) := by
  have e : forecast (joint send L R) out (a+b) s =
      forecast (joint send L R) out b (after (joint send L R) a s) := by
    rw [forecast, after_add, forecast]
  rw [sum_range_add, e, telescope]
  have pre : (∑ i ∈ range a, if covered send L R g h s (S i) (T i) then (0 : ℝ)
      else pivot send L R g out (a+b-1-i) (after (joint send L R) i s)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have lt := mem_range.mp hi
    rw [ite_eq_left ((cutoff i (by omega)).mpr lt)]
  rw [pre,zero_add]
  refine sum_congr rfl fun i hi => ?_
  have lt := mem_range.mp hi
  have no : ¬ (covered send L R g h s (S (a+i)) (T (a+i)) = true) :=
    fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) ((cutoff _ (by omega)).mp h)
  rw [ite_eq_right no, after_add, show a+b-1-(a+i) = b-1-i by omega]

theorem stopped_paid (send L R g h : Plan) (out : List Bool → ℝ)
    (a b : ℕ) (s : List Bool) (S T : (i : ℕ) → Finset (Bits i))
    (cutoff : ∀ i < a+b, covered send L R g h s (S i) (T i) = true ↔ i < a) :
    forecast (joint send L g) out b (after (joint send L R) a s) =
      forecast (joint send L g) out (a+b) s +
        ∑ i ∈ range (a+b), bill send L R g h out s (a+b-1-i) (S i) (T i) := by
  have e := genuine send L R g h out (a+b) s S T
  rw [stopped send L R g h out a b s S T cutoff] at e
  linarith

def extend (mine say : Plan) (u : List Bool → ℝ) (b : Bool) (s : List Bool) : ℝ :=
  if mine s && (say s != b) then 0 else u (b :: s)

theorem extend_eq (send L R : Plan) (u v : List Bool → ℝ) (s : List Bool) :
    (∑ b, extend send L u b s * extend (fun t => !send t) R v b s) =
    u (joint send L R s :: s) * v (joint send L R s :: s) := by
  rw [Fintype.sum_bool]
  cases a : send s <;> cases b : L s <;> cases c : R s <;> simp [joint,extend,a,b,c]

def weigh (send L R g h : Plan) (s : List Bool) (S T : Finset (Bits n))
    (u v : List Bool → ℝ) : ℝ :=
  𝔼 r, value (guesses send L g s S) (u ∘ importWord s) r *
    value (guesses (fun t => !(send t)) R h s T) (v ∘ importWord s) r

theorem weigh_eq (send L R g h : Plan) (s : List Bool) (S T : Finset (Bits n))
    (u v : List Bool → ℝ) :
    weigh send L R g h s S T u v = if covered send L R g h s S T then
      u (after (joint send L R) n s) * v (after (joint send L R) n s) else 0 := by
  unfold weigh covered
  rw [exact_cover]
  simp only [Function.comp_apply, word_after, decide_eq_true_eq]

def advance (send L R g h : Plan) (s : List Bool) (S T : Finset (Bits n))
    (u v : List Bool → ℝ) : ℝ :=
  ∑ b, weigh send L R g h s S T (extend send L u b) (extend (fun t => !(send t)) R v b)

theorem after_succ (p : Plan) (n : ℕ) (s : List Bool) :
    after p (n+1) s = p (after p n s) :: after p n s := by
  rw [after_add p n 1]
  rfl

theorem advance_eq (send L R g h : Plan) (s : List Bool) (S T : Finset (Bits n))
    (u v : List Bool → ℝ) :
    advance send L R g h s S T u v = if covered send L R g h s S T then
      u (after (joint send L R) (n+1) s) * v (after (joint send L R) (n+1) s) else 0 := by
  unfold advance
  simp_rw [weigh_eq, after_succ]
  by_cases e : covered send L R g h s S T = true
  · simp only [ite_eq_left e, extend_eq]
  · simp only [ite_eq_right e, sum_const_zero]

theorem stopped_product (send L R g h : Plan) (u v : ℕ → List Bool → ℝ)
    (a b : ℕ) (s : List Bool) (S T : (i : ℕ) → Finset (Bits i))
    (cutoff : ∀ i < a+b, covered send L R g h s (S i) (T i) = true ↔ i < a) :
    u a (after (joint send L R) a s) * v a (after (joint send L R) a s) =
      u 0 s * v 0 s + ∑ i ∈ range (a+b),
        (advance send L R g h s (S i) (T i) (u (i+1)) (v (i+1)) -
         weigh send L R g h s (S i) (T i) (u i) (v i)) := by
  let f := fun i => u i (after (joint send L R) i s) * v i (after (joint send L R) i s)
  let d := fun i => advance send L R g h s (S i) (T i) (u (i+1)) (v (i+1)) -
    weigh send L R g h s (S i) (T i) (u i) (v i)
  have before (i : ℕ) (hi : i < a) : d i = f (i+1) - f i := by
    have ok := (cutoff i (by omega)).mpr hi
    unfold d f
    rw [advance_eq, weigh_eq, ite_eq_left ok, ite_eq_left ok]
  have late (i : ℕ) (hi : i < b) : d (a+i) = 0 := by
    have no : covered send L R g h s (S (a+i)) (T (a+i)) ≠ true :=
      fun e => Nat.not_lt_of_ge (Nat.le_add_right _ _) ((cutoff _ (by omega)).mp e)
    unfold d
    rw [advance_eq, weigh_eq, ite_eq_right no, ite_eq_right no, sub_zero]
  have total (k : ℕ) : (∑ i ∈ range k, (f (i+1) - f i)) = f k - f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  change f a = f 0 + ∑ i ∈ range (a+b), d i
  rw [sum_range_add, sum_eq_zero (f := fun i => d (a+i))
    (fun i hi => late i (mem_range.mp hi)), add_zero,
    sum_congr rfl (fun i hi => before i (mem_range.mp hi)), total]
  ring

end Proofs.BeeKEM.Security.ScalarTransfer.Record.ParityReplay
end
