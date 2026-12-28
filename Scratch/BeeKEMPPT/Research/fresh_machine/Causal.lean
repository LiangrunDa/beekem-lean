module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace BeeKEM.Causal

open Finset
open scoped Classical

noncomputable section

abbrev Row (n : ℕ) := Fin n → Bool

variable {n : ℕ}

abbrev push (b : Bool) (t : Row n) : Row (n+1) := Fin.cons (α := fun _ ↦ Bool) b t

def part (S : Row (n+1) → Prop) (b : Bool) (t : Row n) : Prop := S (push b t)

def possible : {n : ℕ} → (Row n → Prop) → Row n → Prop
  | 0, S, _ => S Fin.elim0
  | _+1, S, m => if m 0 then ∀ b, possible (part S b) (Fin.tail m)
    else ∃ b, possible (part S b) (Fin.tail m)

def holes (S : Row n → Prop) : ℝ := ∑ u, if S u then (0:ℝ) else 1

theorem split_holes (S : Row (n+1) → Prop) :
    holes S = holes (part S true) + holes (part S false) := by
  let e : Bool × Row n ≃ Row (n+1) := Fin.consEquiv (fun _ ↦ Bool)
  calc
    _ = ∑ z : Bool × Row n, if S (e z) then (0:ℝ) else 1 := by
      exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type,Fintype.sum_bool]; rfl

theorem holes_possible (S : Row n → Prop) : holes (possible S) = holes S := by
  induction n with
  | zero =>
    have he : possible S = S := by
      funext u
      rw [possible,Subsingleton.elim (Fin.elim0 : Row 0) u]
    rw [he]
  | succ n ih =>
    rw [split_holes,split_holes S,← ih (part S true),← ih (part S false)]
    unfold holes
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    have ht : part (possible S) true m ↔ ∀ b, possible (part S b) m := by
      simp [part,possible,push]
    have hf : part (possible S) false m ↔ ∃ b, possible (part S b) m := by
      simp [part,possible,push]
    by_cases l : possible (part S false) m <;>
      by_cases r : possible (part S true) m <;>
      simp [ht,hf,Bool.forall_bool,Bool.exists_bool,l,r]

theorem downward (S : Row n → Prop) (a b : Row n)
    (h : ∀ i, a i = true → b i = true) (hb : possible S b) : possible S a := by
  induction n with
  | zero => simpa [possible] using hb
  | succ n ih =>
    have ht : ∀ i, Fin.tail a i = true → Fin.tail b i = true := fun i ↦ h i.succ
    rw [possible] at hb ⊢
    split
    · next ha =>
        rw [ite_eq_left (h 0 ha)] at hb
        exact fun v ↦ ih _ _ _ ht (hb v)
    · have hu : ∃ v, possible (part S v) (Fin.tail b) := by
        split at hb
        · exact ⟨false,hb false⟩
        · exact hb
      exact hu.imp fun v hv ↦ ih _ _ _ ht hv

structure Fits (S : Row n → Prop) (m : Row n) (F : Row n → Row n) : Prop where
  valid : ∀ u, S (F u)
  free : ∀ u i, m i = true → F u i = u i
  past : ∀ u v i, m i = false →
    (∀ j, j < i → m j = true → u j = v j) → F u i = F v i

theorem join_fits (S : Row (n+1) → Prop) (m : Row (n+1))
    (a : Row (n+1) → Bool) (G : Bool → Row n → Row n)
    (hf : m 0 = true → ∀ u, a u = u 0)
    (hp : m 0 = false → ∀ u v, a u = a v)
    (h : ∀ u, Fits (part S (a u)) (Fin.tail m) (G (a u))) :
    Fits S m (fun u ↦ push (a u) (G (a u) (Fin.tail u))) := by
  constructor
  · exact fun u ↦ (h u).valid _
  · intro u i
    cases i using Fin.cases with
    | zero => intro hm; rw [push,Fin.cons_zero,hf hm u]
    | succ j =>
      intro hm
      rw [push,Fin.cons_succ]
      exact (h u).free _ _ hm
  · intro u v i
    cases i using Fin.cases with
    | zero =>
      intro hm _
      rw [push,push,Fin.cons_zero,Fin.cons_zero,hp hm u v]
    | succ j =>
      intro hm same
      have ha : a u = a v := by
        cases h0 : m 0 with
        | false => exact hp h0 _ _
        | true =>
          rw [hf h0 u,hf h0 v]
          exact same 0 (by simp) h0
      rw [push,push,Fin.cons_succ,Fin.cons_succ,← ha]
      exact (h u).past _ _ j hm fun k hk ↦ same k.succ (Fin.succ_lt_succ_iff.mpr hk)

theorem exists_fits (S : Row n → Prop) (m : Row n) (p : possible S m) :
    ∃ F, Fits S m F := by
  induction n with
  | zero =>
    rw [possible] at p
    exact ⟨fun _ ↦ Fin.elim0,fun _ ↦ p,fun _ i ↦ Fin.elim0 i,fun _ _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    rw [possible] at p
    split at p
    · next h =>
        have hG := Classical.skolem.mp (fun b ↦ ih _ _ (p b))
        obtain ⟨G,hG⟩ := hG
        exact ⟨_,join_fits S m (fun u ↦ u 0) G (fun _ _ ↦ rfl)
          (by simp [h]) (fun u ↦ hG _)⟩
    · next h =>
        obtain ⟨b,hb⟩ := p
        obtain ⟨G,hG⟩ := ih _ _ hb
        exact ⟨_,join_fits S m (fun _ ↦ b) (fun _ ↦ G) (by simp [h])
          (fun _ _ _ ↦ rfl) (fun _ ↦ hG)⟩

theorem trim_fits {S : Row (n+1) → Prop} {m : Row (n+1)} {F : Row (n+1) → Row (n+1)}
    (h : Fits S m F) (b : Bool) (fixed : ∀ u : Row n, F (push b u) 0 = b) :
    Fits (part S b) (Fin.tail m) (fun u ↦ Fin.tail (F (push b u))) := by
  constructor
  · intro u
    unfold part push
    have eq := Fin.cons_self_tail (F (push b u))
    rw [fixed] at eq
    rw [eq]
    exact h.valid _
  · intro u i hi
    exact (h.free (push b u) i.succ hi).trans (Fin.cons_succ ..)
  · intro u v i hi hu
    apply h.past _ _ i.succ hi
    intro j hj hm
    cases j using Fin.cases with
    | zero => simp [push]
    | succ k =>
      rw [push,push,Fin.cons_succ,Fin.cons_succ]
      exact hu k (Fin.succ_lt_succ_iff.mp hj) hm

theorem possible_iff (S : Row n → Prop) (m : Row n) :
    possible S m ↔ ∃ F, Fits S m F := by
  refine ⟨exists_fits S m,?_⟩
  rintro ⟨F,h⟩
  induction n with
  | zero =>
    rw [possible,← Subsingleton.elim (F Fin.elim0) Fin.elim0]
    exact h.valid _
  | succ n ih =>
    rw [possible]
    split
    · next hm =>
        intro b
        exact ih _ _ _ (trim_fits h b fun u ↦ (h.free (push b u) _ hm).trans (Fin.cons_zero ..))
    · next hm =>
        let b := F (fun _ ↦ false) 0
        exact ⟨b,ih _ _ _ (trim_fits h b fun u ↦ h.past _ _ 0 (Bool.eq_false_of_not_eq_true hm)
          fun j hj ↦ (Fin.not_lt_zero j hj).elim)⟩

end

end BeeKEM.Causal
