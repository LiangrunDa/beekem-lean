import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Public supports for alternating differences of an adaptive equality-query computation.
A disabled entry always returns false, regardless of the proposed value. -/

namespace BeeKEM.EqualitySupport

open Finset
noncomputable section

variable {I V : Type} [DecidableEq I]

abbrev Partial (I V : Type) := I → Option V

def put (b : Partial I V) (t : Finset I) (a : I → V) : Partial I V :=
  fun i ↦ if i ∈ t then some (a i) else b i

def mix (f : Partial I V → ℝ) (b : Partial I V) (t : Finset I) (a : I → V) : ℝ :=
  ∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card * f (put b u a)

theorem step (f : Partial I V → ℝ) (b : Partial I V) (a : I → V)
    {i : I} {t : Finset I} (absent : i ∉ t) :
    mix f b (insert i t) a =
      mix f b t a - mix f (Function.update b i (some (a i))) t a := by
  unfold mix
  rw [sum_powerset_insert absent, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro u hu
  have no : i ∉ u := notMem_mono (mem_powerset.mp hu) absent
  have e : put b (insert i u) a = put (Function.update b i (some (a i))) u a := by
    funext j
    by_cases h : j = i
    · subst j
      simp [put,no]
    simp [put,h]
  rw [e,card_insert_of_notMem no,pow_succ]
  ring

theorem inversion (f : Partial I V → ℝ) (b : Partial I V) (t : Finset I) (a : I → V) :
    (∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card * mix f b u a) = f (put b t a) := by
  induction t using Finset.induction_on generalizing b with
  | empty =>
    simp [mix]
  | @insert i t hi ih =>
    rw [sum_powerset_insert hi,ih]
    let b' := Function.update b i (some (a i))
    have e : put b (insert i t) a = put b' t a := by
      funext j
      by_cases h : j = i
      · subst j
        simp [put,b',hi]
      simp [put,b',h]
    rw [e,← ih b',← ih b,← sum_add_distrib]
    refine sum_congr rfl fun u hu ↦ ?_
    have no : i ∉ u := notMem_mono (mem_powerset.mp hu) hi
    rw [step f b a no,card_insert_of_notMem no,pow_succ]
    unfold b'
    ring

/-- This condition follows by induction on the actual steps of a deterministic
decision tree. Only the queries on the first execution are checked. -/
def Local (f : Partial I V → ℝ) (queries : Partial I V → Finset (I × V)) : Prop :=
  ∀ b c, (∀ q ∈ queries b, (b q.1 = some q.2 ↔ c q.1 = some q.2)) → f b = f c

theorem needs_query {f : Partial I V → ℝ} {queries : Partial I V → Finset (I × V)}
    (hf : Local f queries) {t : Finset I} (ne : t.Nonempty) (b : Partial I V)
    (blank : ∀ i ∈ t, b i = none) (a : I → V) (nz : mix f b t a ≠ 0) :
    ∃ i ∈ t, (i,a i) ∈ queries b := by
  by_contra h
  have same (u : Finset I) (hu : u ∈ t.powerset) : f (put b u a) = f b := by
    refine (hf b _ ?_).symm
    rintro ⟨i,v⟩ hv
    by_cases hi : i ∈ u
    · have hit := mem_powerset.mp hu hi
      have diff : a i ≠ v := by
        intro eq
        subst v
        exact h ⟨i,hit,hv⟩
      simp [put,hi,blank i hit,diff]
    simp [put,hi]
  apply nz
  unfold mix
  rw [sum_congr rfl (fun u hu ↦ congrArg ((-1 : ℝ) ^ u.card * ·) (same u hu)),← sum_mul]
  have eq : (∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card) = 0 := by
    obtain ⟨i,hi⟩ := ne
    conv_lhs => rw [← insert_erase hi, sum_powerset_insert (notMem_erase i t)]
    apply eq_neg_iff_add_eq_zero.mp
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hu) (notMem_erase _ _)),pow_succ]
    ring
  rw [eq,zero_mul]

variable [Fintype I] [DecidableEq V]

def script (queries : Partial I V → Finset (I × V)) : ℕ → Partial I V → Finset (Partial I V)
  | 0, _ => {fun _ ↦ none}
  | n+1, b =>
    (queries b).biUnion fun q ↦
      ((script queries n b) ∪
       (script queries n (Function.update b q.1 (some q.2)))).image
          (fun r ↦ Function.update r q.1 (some q.2))

theorem count (queries : Partial I V → Finset (I × V))
    (N : Nat) (bound : ∀ b, (queries b).card ≤ N) (n : Nat) (b : Partial I V) :
    (script queries n b).card ≤ (2*N)^n := by
  induction n generalizing b with
  | zero => simp [script]
  | succ n ih =>
    rw [script,pow_succ]
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (g := fun _ ↦ (2*N)^n + (2*N)^n) ?_).trans ?_
    · intro q _
      exact card_image_le.trans (card_union_le _ _ |>.trans (Nat.add_le_add (ih _) (ih _)))
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (bound b)).trans (le_of_eq (by ring))

theorem recover {f : Partial I V → ℝ} {queries : Partial I V → Finset (I × V)}
    (hf : Local f queries) (t : Finset I) (b : Partial I V) (blank : ∀ i ∈ t, b i = none)
    (a : I → V) (nz : mix f b t a ≠ 0) :
    put (fun _ ↦ none) t a ∈ script queries t.card b := by
  induction t using Finset.strongInductionOn generalizing b
  · rename_i t ih
    by_cases h0 : t = ∅
    · subst t
      simp only [card_empty,script,mem_singleton]
      funext j
      simp [put]
    obtain ⟨i,hi,hq⟩ := needs_query hf (ne_empty_iff_nonempty.mp h0) b blank a nz
    have lt := erase_ssubset hi
    have no : i ∉ t.erase i := notMem_erase i t
    have split := step f b a no
    rw [insert_erase hi] at split
    rw [split] at nz
    rw [← card_erase_add_one hi,script]
    refine mem_biUnion.mpr ⟨(i,a i),hq,mem_image.mpr
      ⟨put (fun _ ↦ none) (t.erase i) a,?_,?_⟩⟩
    · apply mem_union.mpr
      by_cases z : mix f b (t.erase i) a = 0
      · right
        refine ih (t.erase i) lt _ ?_ ?_
        · intro j hj
          have h := mem_erase.mp hj
          simp [Function.update_of_ne h.1,blank j h.2]
        intro zz
        exact nz (sub_eq_zero.mpr (z.trans zz.symm))
      left
      exact ih (t.erase i) lt b (fun j hj ↦ blank j (mem_erase.mp hj).2) z
    · funext j
      by_cases e : j = i
      · subst j
        simp [put,hi]
      simp [put,e]

/-- This coefficient needs only the candidate vector, not the actual vector. -/
def weight (f : Partial I V → ℝ) (t : Finset I) (c : Partial I V) : ℝ :=
  ∑ u ∈ t.powerset, (-1 : ℝ) ^ u.card * f (fun i ↦ if i ∈ u then c i else none)

omit [Fintype I] [DecidableEq V] in
theorem at_point (f : Partial I V → ℝ) (t : Finset I) (a : I → V) :
    weight f t (put (fun _ ↦ none) t a) = mix f (fun _ ↦ none) t a := by
  refine sum_congr rfl fun u hu ↦ ?_
  refine congrArg (_ * ·) (congrArg f ?_)
  funext i
  by_cases hi : i ∈ u
  · simp [put,hi,mem_powerset.mp hu hi]
  simp [put,hi]

/-- Exact signed expansion against equality to the public list. -/
theorem display {f : Partial I V → ℝ} {queries : Partial I V → Finset (I × V)}
    (hf : Local f queries) (t : Finset I) (a : I → V) :
    mix f (fun _ ↦ none) t a =
      ∑ c ∈ script queries t.card (fun _ ↦ none),
        if put (fun _ ↦ none) t a = c then weight f t c else 0 := by
  rw [sum_ite_eq,at_point]
  split
  · rfl
  rename_i h
  by_contra ne
  exact h (recover hf t (fun _ ↦ none) (fun _ _ ↦ rfl) a ne)

/-- Deterministic interactive computations with arbitrarily repeated queries. -/
inductive Run (I V : Type)
  | leaf (score : ℝ)
  | ask (index : I) (value : V) (yes no : Run I V)

namespace Run

def eval : Run I V → Partial I V → ℝ
  | .leaf s, _ => s
  | .ask i v y n, b => if b i = some v then eval y b else eval n b

def trace : Run I V → Partial I V → Finset (I × V)
  | .leaf _, _ => ∅
  | .ask i v y n, b => insert (i,v) (if b i = some v then trace y b else trace n b)

omit [Fintype I] in
theorem coherent (T : Run I V) : Local T.eval T.trace := by
  induction T with
  | leaf => exact fun _ _ _ ↦ rfl
  | ask i v y n iy ineg =>
    intro b c h
    have he : b i = some v ↔ c i = some v := h (i,v) (by simp [trace])
    by_cases e : b i = some v
    · simp only [eval,e,he.mp e,ite_true]
      exact iy b c fun q hq ↦ h q (by simp only [trace,e,ite_true]; exact mem_insert_of_mem hq)
    · have ec := mt he.mpr e
      simp only [eval,e,ec,ite_false]
      exact ineg b c fun q hq ↦ h q (by simp only [trace,e,ite_false]; exact mem_insert_of_mem hq)

end Run

end
end BeeKEM.EqualitySupport
