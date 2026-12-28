module

public import Proofs.BeeKEM.PPT.Frontier.PolarTuples
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar.Tuples

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

theorem size_time (p : Inputs S W m q r) (d : Nat) :
    ComputableInPolyTime (size q d) encUnary encUnary :=
  binary_clog_two.comp (unary_to_binary.comp ((unary_pow d).comp
    (unary_add' p.size.queries (.const 1))))

private def ordered (Q d j : Nat) : Bool :=
  (List.finRange d).all fun a ↦ (List.finRange d).all fun b ↦
    Inspect.implies (decide (a < b)) (decide (digits Q d j a < digits Q d j b))

private def selected (Q d j x : Nat) (B : Finset (Fin d)) : Bool :=
  decide (j < (Q+1)^d) && ordered Q d j &&
    (List.finRange d).any fun i ↦ decide (i ∈ B) && decide (digits Q d j i = x)

private theorem ordered_iff (Q d j : Nat) :
    ordered Q d j = true ↔ StrictMono (digits Q d j) := by
  simp only [ordered, List.all_eq_true, List.mem_finRange, true_implies, Inspect.implies_iff,
    decide_eq_true_eq]
  exact ⟨fun ok a b ab ↦ ok a b ab, fun ok _ _ ab ↦ ok ab⟩

private theorem selected_iff (Q d j x : Nat) (B : Finset (Fin d)) :
    selected Q d j x B = true ↔ x ∈ select Q d j B := by
  simp only [selected, Bool.and_eq_true, decide_eq_true_eq, ordered_iff, List.any_eq_true,
    List.mem_finRange, true_and, select]
  split <;> simp_all [Finset.mem_image]

private theorem select_min (Q d j : Nat) (B : Finset (Fin d)) :
    select Q d (min ((Q+1)^d) j) B = select Q d j B := by
  by_cases low : j < (Q+1)^d
  · rw [min_eq_right low.le]
  rw [min_eq_left (Nat.not_lt.mp low)]
  simp [select, low]

section
variable {A ι : Type} {enc : A ↪ Word} {f : A → ι → Bool} {Q j x : A → Nat}

private theorem all_time (L : List ι)
    (hf : ∀ i, ComputableInPolyTime (fun a ↦ f a i) enc encBool) :
    ComputableInPolyTime (fun a ↦ L.all (f a)) enc encBool := by
  induction L with
  | nil => exact .const true
  | cons i L ih => exact bool_and' (hf i) ih

private theorem any_time (L : List ι)
    (hf : ∀ i, ComputableInPolyTime (fun a ↦ f a i) enc encBool) :
    ComputableInPolyTime (fun a ↦ L.any (f a)) enc encBool := by
  induction L with
  | nil => exact .const false
  | cons i L ih => exact bool_or' (hf i) ih

private theorem digits_time {d : Nat} (i : Fin d)
    (hQ : ComputableInPolyTime Q enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ digits (Q a) d (j a) i) enc encUnary := by
  have base := unary_add' hQ (.const 1)
  exact unary_mod' (unary_div' hj ((unary_pow i.val).comp base)) base

private theorem selected_time (d : Nat) (B : Finset (Fin d))
    (hQ : ComputableInPolyTime Q enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ selected (Q a) d (j a) (x a) B) enc encBool := by
  have test := unary_lt' hj ((unary_pow d).comp (unary_add' hQ (.const 1)))
  have sort : ComputableInPolyTime (fun a ↦ ordered (Q a) d (j a)) enc encBool := by
    unfold ordered
    refine all_time _ fun i ↦ all_time _ fun l ↦ ?_
    exact Inspect.implies_time (.const (decide (i < l)))
      (unary_lt' (digits_time i hQ hj) (digits_time l hQ hj))
  unfold selected
  refine bool_and' (bool_and' test sort) (any_time _ fun i ↦ ?_)
  exact bool_and' (.const (decide (i ∈ B))) ((digits_time i hQ hj).decide_eq' hx)
end

theorem chosen_fast (p : Inputs S W m q r) (d : Nat) (B : Finset (Fin d)) :
    Fast (Extra.width r (size q d)) (chosen q r d B) := by
  let read (v : (Nat × Word) × Nat) :=
    let z := v.1.1
    let j := ofBits v.1.2 % 2^(size q d z)
    selected (q z) d (min (amount q d z) j) v.2 B
  refine ⟨read, ?_, ?_⟩
  · have c := ComputableInPolyTime.fst (encProd encUnary encBits) encUnary
    have x := ComputableInPolyTime.snd (encProd encUnary encBits) encUnary
    have hq := p.size.queries.comp c.fst'
    have n := (unary_pow d).comp (unary_add' hq (.const 1))
    have j := binary_mod' (bitsToNat.comp c.snd') (binary_two_pow.comp ((size_time p d).comp c.fst'))
    exact selected_time d B hq (binary_min_unary' n j) x
  · intro z a i
    have value : ofBits (toss a) = a.val := by rw [toss, rank_word, Equiv.apply_symm_apply]
    have index : (Extra.unpack r (size q d) z a.val).2.val = a.val % 2^(size q d z) := by
      unfold Extra.unpack
      simp only [Nat.mod_eq_of_lt a.isLt]
      rfl
    dsimp only [read, chosen]
    rw [value, index, selected_iff, amount, select_min]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar.Tuples
