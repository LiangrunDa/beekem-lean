module

public import Proofs.BeeKEM.Security.SelectLevelsTraceScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

variable {E : Evidence m q h} {a b : Address m q h} {i j : Slot q}
    {S : Finset (Address m q h)} {M N : Profile m q} {hh : 0 < h}

def pack (S : Finset (Address m q h)) : Profile m q where
  initial u := decide (init u ∈ S)
  keep j := (univ.filter fun l : Fin h ↦ focus j l ∈ S).sup fun l ↦ l.val+1

theorem cap (S : Finset (Address m q h)) (j : Slot q) :
    (pack S).keep j ≤ h := by
  simp only [pack]
  exact Finset.sup_le fun l _ ↦ l.isLt

theorem below {l : Nat} :
    l < (pack S).keep j ↔ ∃ u : Fin h, focus j u ∈ S ∧ l ≤ u.val := by
  simp only [pack,Finset.lt_sup_iff,mem_filter,mem_univ,true_and,Nat.lt_succ_iff]

theorem marked (mem : a ∈ S) : (pack S).mark a = true := by
  rcases a with b|_|⟨j,l⟩
  · exact decide_eq_true mem
  · rfl
  exact decide_eq_true (below.mpr ⟨l,mem,le_rfl⟩)

def Contains (N M : Profile m q) : Prop :=
  (∀ u, M.initial u = true → N.initial u = true) ∧ ∀ j, M.keep j ≤ N.keep j

theorem Contains.eq (le : Contains N M) (ge : Contains M N) : N = M := by
  have init : N.initial = M.initial :=
    funext fun u ↦ Bool.eq_iff_iff.mpr ⟨ge.1 u,le.1 u⟩
  have keep : N.keep = M.keep := funext fun j ↦ le_antisymm (ge.2 j) (le.2 j)
  cases M; cases N; congr

theorem Contains.leaves (le : Contains N M) : Neighborhood.Sub M.leaves N.leaves :=
  ⟨le.1,fun j on ↦ decide_eq_true
    ((of_decide_eq_true on : 0 < M.keep j).trans_le (le.2 j))⟩

theorem contains_of_marks (ok : ∀ a ∈ S, M.mark a = true) : Contains M (pack S) := by
  refine ⟨fun u on ↦ ok (init u) (of_decide_eq_true on),fun j ↦ ?_⟩
  simp only [pack]
  exact Finset.sup_le fun l mem ↦
    (of_decide_eq_true (ok (focus j l) (mem_filter.mp mem).2) : l.val < M.keep j)

theorem test_of_mark (v : E.Valid M) (on : M.mark a = true) : localTest M a E := by
  rcases a with u|_|⟨j,l⟩
  · exact v.1 u on
  · trivial
  have high : l.val < M.keep j := of_decide_eq_true on
  exact (v.2 j).mono high ⟨fun _ ↦ id,fun _ _ ↦ min_le_left _ _⟩ le_rfl

theorem valid_pack (tests : ∀ a ∈ S, localTest (pack S) a E) : E.Valid (pack S) := by
  refine ⟨fun u on ↦ tests (init u) (of_decide_eq_true on),fun j ↦ ?_⟩
  by_cases pos : 0 < (pack S).keep j
  · obtain ⟨l,mem,ge⟩ := (below (j := j) (S := S)).mp
      (show (pack S).keep j - 1 < (pack S).keep j by omega)
    have le : l.val < (pack S).keep j := of_decide_eq_true (marked mem)
    have eq : (pack S).keep j = l.val+1 := by omega
    rw [eq]
    exact tests _ mem
  exact ⟨fun h ↦ (pos h).elim,fun _ _ _ lt ↦ (pos (Nat.zero_lt_of_lt lt)).elim⟩

def extract (E : Evidence m q h) (a : Address m q h) := pack (closure E a)

theorem start (E : Evidence m q h) (a : Address m q h) :
    (extract E a).mark a = true := marked (mem_closure.mpr .refl)

theorem deep (E : Evidence m q h) (hh : 0 < h) (i : Slot q) :
    (extract E (Links.root hh i)).keep i = h :=
  le_antisymm (cap ..) ((root_mark hh).mp (start _ _))

theorem valid_of_open (all : ∀ b, Route E a b → ¬ Links.stop E b) :
    E.Valid (extract E a) := by
  apply valid_pack
  intro b mem
  have path := mem_closure.mp mem
  by_contra no
  obtain ⟨c,link,miss⟩ := (fail_step no).resolve_left (all b path)
  exact miss (marked (mem_closure.mpr (path.tail link)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
