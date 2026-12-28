module

public import Proofs.BeeKEM.Security.SelectLevelsBandsSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)

variable {t : Transcript (User m)} {i j : Slot q} {a : Coord m q}
    {k R d A B : Nat} {hh : 0 < h} {M N : Profile m q} {T : Finset (Coord m q)}

abbrev Line (m q A : Nat) := Fin (A+1) → Coord m q
abbrev Label (m q h A B : Nat) := Fin (h+1) × Line m q A × Line m q B

def coords (i : Slot q) (t : Transcript (User m)) :=
  (t.log.filterMap (Cover.entry i)).dedup

def plus (M : Profile m q) (xs : List (Coord m q)) (d : Nat) :=
  xs.filter fun a ↦ decide (threshold (d-1) a < level M a)

def minus (N : Profile m q) (xs : List (Coord m q)) (d : Nat) :=
  xs.filter fun a ↦ decide (level N a < threshold d a)

theorem coords_eq (i : Slot q) (t : Transcript (User m)) :
    (coords i t).toFinset = touched i t.log := by
  ext
  simp [coords,touched]

theorem coords_len (i : Slot q) (t : Transcript (User m)) :
    (coords i t).length ≤ t.log.length :=
  (List.Sublist.length_le (List.dedup_sublist (l := t.log.filterMap (Cover.entry i)))).trans (List.length_filterMap_le ..)

theorem plus_eq (M : Profile m q) (xs : List (Coord m q)) (d : Nat) :
    (plus M xs d).toFinset = above M xs.toFinset (d-1) := by
  simp [plus,List.toFinset_filter,above]

theorem minus_eq (N : Profile m q) (xs : List (Coord m q)) (d : Nat) :
    (minus N xs d).toFinset = below N xs.toFinset d := by
  simp [minus,List.toFinset_filter,below]

def sample (A : Nat) (xs : List (Coord m q)) : Line m q A :=
  fun j ↦ if ok : j.val < xs.length then xs[j.val] else .inl 0

def Listed (T : Finset (Coord m q)) (p : Line m q A) : Prop :=
  Function.Injective p ∧ ∀ j, p j ∈ T

theorem sampled {xs : List (Coord m q)} (nd : xs.Nodup) (enough : A < xs.length) :
    Listed xs.toFinset (sample A xs) := by
  have lt : ∀ j : Fin (A+1), j.val < xs.length :=
    fun j ↦ (Nat.le_of_lt_succ j.isLt).trans_lt enough
  constructor
  · intro j l eq
    simp only [sample,dite_eq_left (lt _)] at eq
    exact Fin.ext (nd.getElem_inj_iff.mp eq)
  intro j
  simp only [sample,dite_eq_left (lt _),List.mem_toFinset]
  exact List.getElem_mem _

def Named (M N : Profile m q) (T : Finset (Coord m q)) (c : Label m q h A B) : Prop :=
  0 < c.1.val ∧ Listed (above M T (c.1.val-1)) c.2.1 ∧ Listed (below N T c.1.val) c.2.2

theorem named {xs : List (Coord m q)} (nd : xs.Nodup) {d : Fin (h+1)}
    (ok : Split M N xs.toFinset A B d.val) :
    Named M N xs.toFinset (d,sample A (plus M xs d.val),sample B (minus N xs d.val)) := by
  obtain ⟨pos,one,two⟩ := ok
  rw [← plus_eq] at one
  rw [← minus_eq] at two
  refine ⟨pos,?_,?_⟩
  · rw [← plus_eq]
    exact sampled (nd.filter _) (one.trans_le (List.toFinset_card_le _))
  rw [← minus_eq]
  exact sampled (nd.filter _) (two.trans_le (List.toFinset_card_le _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands
