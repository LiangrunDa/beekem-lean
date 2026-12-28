module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

abbrev Marks (q : Nat) := Finset (Wide.Slot q)

def owned (qs : List (Query (User m))) (X : Mask m q) (x : User m) : Marks q :=
  Finset.univ.filter fun i ↦ X.row i = true ∧ (x,i.val+1) ∈ Scan.updates qs

theorem mem_owned : i ∈ owned qs X x ↔ X.row i = true ∧ Query.update x (i.val+1) ∈ qs := by
  simp only [owned,Finset.mem_filter,Finset.mem_univ,true_and,Scan.mem_updates]

def rank (qs : List (Query (User m))) (Y : Mask m q) (x : User m) (i : Wide.Slot q) :=
  ((owned qs Y x).filter (· ≤ i)).card

theorem rank_eq (le : i ≤ j)
    (free : ∀ u ∈ owned qs Y x, i < u → u ≤ j → False) :
    rank qs Y x i = rank qs Y x j := by
  apply congrArg Finset.card
  ext u
  rw [Finset.mem_filter,Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1,h.2.trans le⟩,fun h ↦ ⟨h.1,le_of_not_gt fun bad ↦ free _ h.1 bad h.2⟩⟩

theorem rank_lt {u : Wide.Slot q} (hit : u ∈ owned qs Y x) (lt : i < u) (le : u ≤ j) :
    rank qs Y x i < rank qs Y x j := by
  apply Finset.card_lt_card
  refine ⟨fun a ha ↦ ?_,?_⟩
  · obtain ⟨mem,bound⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨mem,bound.trans (lt.le.trans le)⟩
  · exact fun h ↦ lt.not_ge (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hit,le⟩))).2

def classes (qs : List (Query (User m))) (X Y : Mask m q) (x : User m) : Finset Nat :=
  if (owned qs X x).Nonempty then (owned qs X x).image (rank qs Y x)
  else if X.initial x then {0} else ∅

def labels (qs : List (Query (User m))) (X Y : Mask m q) : Finset (User m × Nat) :=
  Finset.univ.biUnion fun x ↦ (classes qs X Y x).image fun d ↦ (x,d)

theorem mem_labels : (x,d) ∈ labels qs X Y ↔ d ∈ classes qs X Y x := by
  simp [labels]

theorem mem_classes : d ∈ classes qs X Y x ↔
    (∃ i ∈ owned qs X x, rank qs Y x i = d) ∨
      (owned qs X x = ∅ ∧ X.initial x = true ∧ d = 0) := by
  by_cases any : (owned qs X x).Nonempty
  · simp only [classes,ite_eq_left any,Finset.mem_image,any.ne_empty,false_and,or_false]
  have none := Finset.not_nonempty_iff_eq_empty.mp any
  cases bit : X.initial x <;> simp [classes,none,bit]

theorem row_label (hit : i ∈ owned qs X x) :
    (x,rank qs Y x i) ∈ labels qs X Y :=
  mem_labels.mpr (mem_classes.mpr (.inl ⟨_,hit,rfl⟩))

theorem leaf_label (bit : X.initial x = true) :
    ∃ d, (x,d) ∈ labels qs X Y := by
  rcases (owned qs X x).eq_empty_or_nonempty with none|⟨i,hit⟩
  · exact ⟨0,mem_labels.mpr (mem_classes.mpr (.inr ⟨none,bit,rfl⟩))⟩
  · exact ⟨_,row_label hit⟩

def span (qs : List (Query (User m))) (X Y : Mask m q) (x : User m) (d : Nat) : View :=
  ((owned qs X x).filter fun i ↦ rank qs Y x i = d).image fun i ↦ i.val+1

theorem mem_span : e ∈ span qs X Y x d ↔ ∃ i ∈ owned qs X x, rank qs Y x i = d ∧ i.val+1 = e := by
  simp only [span,Finset.mem_image,Finset.mem_filter,and_assoc]

theorem span_inside (hit : e ∈ span qs X Y x d) :
    (ends q (span qs X Y x d)).1.val ≤ e ∧ e ≤ (ends q (span qs X Y x d)).2.val := by
  let L := span qs X Y x d
  have h : L.Nonempty := ⟨_,hit⟩
  obtain ⟨i,_,_,rfl⟩ := mem_span.mp hit
  rw [ends,dite_eq_left h]
  exact ⟨(min_le_left _ _).trans (L.min'_le _ hit),le_min (L.le_max' _ hit) i.isLt⟩

theorem span_avoids (disjoint : Sub X (flip Y)) (hit : i ∈ owned qs Y x)
    (lo : (ends q (span qs X Y x d)).1.val ≤ i.val+1)
    (hi : i.val+1 ≤ (ends q (span qs X Y x d)).2.val) : False := by
  let L := span qs X Y x d
  by_cases h : L.Nonempty
  · rw [ends,dite_eq_left h] at lo hi
    obtain ⟨u,hu,eu,a⟩ := mem_span.mp (L.min'_mem h)
    obtain ⟨v,_,ev,b⟩ := mem_span.mp (L.max'_mem h)
    have le : u ≤ i := by
      change min (L.min' h) (q+1) ≤ i.val+1 at lo
      rw [← a,min_eq_left u.isLt] at lo
      exact Nat.le_of_succ_le_succ lo
    have lt : u < i := le.lt_of_ne fun same ↦ by
      subst u
      have yes := disjoint.2 i (mem_owned.mp hu).1
      simp only [flip,(mem_owned.mp hit).1,Bool.not_true,Bool.false_eq_true] at yes
    have ge : i ≤ v := by
      change i.val+1 ≤ min (L.max' h) (q+1) at hi
      rw [← b] at hi
      exact Nat.le_of_succ_le_succ (hi.trans (min_le_left _ _))
    exact (rank_lt hit lt ge).ne (eu.trans ev.symm)
  · rw [ends,dite_eq_right h] at hi
    exact (Nat.succ_pos _).not_ge hi

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
