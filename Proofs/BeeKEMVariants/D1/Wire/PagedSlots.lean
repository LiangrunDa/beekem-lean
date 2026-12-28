module

public import Proofs.BeeKEMVariants.D1.Wire.PagedBook

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {Q M i j : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} {is : List ℕ}

def first (is : List ℕ) := is.reverse.dedup.reverse

theorem first_step (is : List ℕ) (j : ℕ) :
    first (is ++ [j]) = if j ∈ is then first is else first is ++ [j] := by
  by_cases h : j ∈ is
  · have mem := List.mem_reverse.mpr h
    simp [first,h,List.dedup_cons_of_mem mem]
  have miss : j ∉ is.reverse := by simpa
  simp [first,h,List.dedup_cons_of_notMem miss]

theorem first_set (is : List ℕ) : (first is).toFinset = is.toFinset := by
  ext i
  simp [first]

theorem first_once (is : List ℕ) : (first is).Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)

def number (q : Fin Q) (is : List ℕ) (j : ℕ) : Fin Q :=
  if h : is.idxOf j < Q then ⟨is.idxOf j,h⟩ else q

theorem ticket (q : Fin Q) (n : is.length < Q) (i : ℕ) :
    (number q is i).val = is.idxOf i := by
  rw [number,dite_eq_left (List.idxOf_le_length.trans_lt n)]

theorem fixed {js : List ℕ} (q r : Fin Q) (n : (is++js).length < Q) (mem : i ∈ is) :
    number q is i = number r (is++js) i := by
  apply Fin.ext
  rw [ticket r n,ticket q (by rw [List.length_append] at n; omega)]
  simp [List.idxOf_append,mem]

variable (tr : Trace Q M α β γ A)

theorem before (mem : i ∈ inbox tr q a) : i < (tr.idx q).state.hist.rank :=
  (tr.idx q).state.hist.before ((tr.idx q).state.hist.sub a.author mem)

theorem limit (pub : tr.Posted q a) (nodup : is.Nodup)
    (all : is.toFinset = inbox tr q a) : is.length < Q := by
  have sub : inbox tr q a ⊆ Finset.Ico 1 (tr.idx q).state.hist.rank := by
    intro j h
    have pos := (tr.idx q).state.hist.positive j ((tr.idx q).state.hist.sub a.author h)
    exact Finset.mem_Ico.mpr ⟨pos,before tr h⟩
  have hi := D1Traverse.bounded (tr.birth pub)
  rw [← List.toFinset_card_of_nodup nodup,all]
  exact (Finset.card_le_card sub).trans_lt (by rw [Nat.card_Ico]; omega)

theorem distinct (pub : tr.Posted q a) (nodup : is.Nodup)
    (all : is.toFinset = inbox tr q a) :
    Slots tr q a (number q is) ∧
      (number q is (tr.idx q).state.hist.rank).val = is.length := by
  have bound := limit tr pub nodup all
  have inside (i : ℕ) (m : i ∈ inbox tr q a) : i ∈ is := List.mem_toFinset.mp (all.symm ▸ m)
  constructor
  · intro i hi j hj equal
    have same := congrArg Fin.val equal
    rw [ticket q bound,ticket q bound] at same
    rcases Finset.mem_insert.mp hi with h|h
    · rcases Finset.mem_insert.mp hj with h'|h'
      · exact h.trans h'.symm
      exact (List.idxOf_inj (inside _ h')).mp same.symm |>.symm
    exact (List.idxOf_inj (inside _ h)).mp same
  rw [ticket q bound,List.idxOf_eq_length_iff]
  intro found
  have got := List.mem_toFinset.mpr found
  rw [all] at got
  exact (before tr got).false

end BeeKEMVariants.Dynamic.D1Wire.Paged
