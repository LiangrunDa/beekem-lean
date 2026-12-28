module

public import Proofs.BeeKEMVariants.D1.Tables.FlatRef

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

def half (i : Nat) := i / 2

def above (v i : Nat) : Bool :=
  decide (0 < i) && (List.range v).any fun k ↦ decide (half^[k] (half v) = i)

theorem above_iff (v i : Nat) : above v i = true ↔ i ∈ Heap.path v := by
  have gen (n : Nat) : ∀ v ≤ n,
      (0 < i ∧ ∃ k < n, half^[k] (half v) = i) ↔ i ∈ Heap.path v := by
    induction n with
    | zero =>
      intro v hv
      have eq : v = 0 := by omega
      rw [eq, Heap.path]
      simp
    | succ n ih =>
      intro v hv
      by_cases big : 2 ≤ v
      · rw [Heap.parent_step big, Finset.mem_insert, ← ih (v/2) (by omega)]
        constructor
        · rintro ⟨pos, k, hk, eq⟩
          cases k with
          | zero => exact .inl eq.symm
          | succ k => exact .inr ⟨pos, k, by omega, eq⟩
        · rintro (rfl | ⟨pos, k, hk, eq⟩)
          · exact ⟨by omega, 0, by omega, rfl⟩
          · exact ⟨pos, k+1, by omega, eq⟩
      · have small : half v = 0 := by unfold half; omega
        have zero (k : Nat) : half^[k] 0 = 0 := Function.iterate_fixed (show half 0 = 0 from rfl) k
        rw [Heap.path, dite_eq_right big]
        simp [small, zero]
        omega
  simpa only [above, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    using gen v v le_rfl

theorem half_bound (k v : Nat) : half^[k] v ≤ v := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Nat.div_le_self _ _).trans ih

variable {k v r : A → Nat}

@[fun_prop] theorem half_time (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a ↦ half (v a)) enc encUnary :=
  unary_div' hv (.const 2)

@[fun_prop] theorem halves_time (hv : ComputableInPolyTime v enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a ↦ half^[k a] (v a)) enc encUnary := by
  apply ComputableInPolyTime.iterate hk hv (half_time id') hv.polyBounded_length
  intro x i _
  change (unaryWord (half^[i] (v x))).length ≤ (unaryWord (v x)).length
  rw [unaryWord_length, unaryWord_length]
  exact half_bound _ _

@[fun_prop] theorem above_time (hv : ComputableInPolyTime v enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a ↦ above (v a) (r a)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have ok := (halves_time (half_time (hv.comp p)) i).decide_eq' (hr.comp p)
  exact bool_and' (unary_lt' (.const 0) hr) (anyWith ok id' (unary_range' hv))

def mask (n : Nat) (test : Nat → Bool) := encList encUnary ((List.range n).filter test)

theorem mask_value {D : Finset Nat} {test : Nat → Bool} (sub : D ⊆ Heap.parents n)
    (h : ∀ i, test i = true ↔ i ∈ D) : mask n test = viewCode D := by
  unfold mask viewCode
  rw [← Finset.sort_range n]
  apply congrArg (encList encUnary)
  apply filter_sorted_view
  intro i
  rw [h]
  exact ⟨fun hi ↦ ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp (sub hi)).2,hi⟩,And.right⟩

@[fun_prop] theorem mask_time {test : A → Nat → Bool}
    (hv : ComputableInPolyTime v enc encUnary)
    (ht : ComputableInPolyTime (fun a : A × Nat ↦ test a.1 a.2)
      (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ mask (v a) (test a)) enc encBits :=
  (filterWith ht id' (unary_range' hv)).of_enc_eq fun _ ↦ rfl

end BeeKEMVariants.Dynamic.Flat
