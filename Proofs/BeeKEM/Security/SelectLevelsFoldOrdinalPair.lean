module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalAgree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Ordinal

open Turns (atSlot)

variable {b : User m} {r : Transcript (User m)} {c : Nat}

def compatible (hh : 0 < h) (k : Nat) (i : Slot q) (r t : Transcript (User m)) :=
  Disjoint (Cuts.initial hh i r) (LeafChoice.blocked k t) ∧
  ∀ j ∈ Cuts.old hh i r, ∀ l ∈ Cuts.held k i t, ∀ x,
    Query.update x (j.val+1) ∈ r.log → Query.update x (l.val+1) ∈ t.log →
      atSlot r j x ≠ atSlot t l x

variable (left : Replay.RealLog q hh k r) (one : Screen.Accept k i.val r)
    (right : Replay.RealLog q hh k t) (two : Screen.Accept k i.val t)
include left one right two

theorem pair_iff : agrees hh k i r t ↔ compatible hh k i r t := by
  rw [coord_iff,compatible,disjoint_left]
  constructor
  · intro all
    constructor
    · intro x yes no
      exact all (.inl x) (inl_mem_disjSum.mpr yes) (.inl x) (inl_mem_disjSum.mpr no) rfl
    intro j hj l hl x first last eq
    apply all (.inr j) (inr_mem_disjSum.mpr hj) (.inr l) (inr_mem_disjSum.mpr hl)
    rw [key_of left first,key_of right last,eq]
  rintro ⟨ini,rows⟩ c yes d no eq
  have v := valid_need left one yes
  have w := valid_avoid right two no
  rcases c with x|j <;> rcases d with y|l
  · have same : x = y := congrArg Prod.fst eq
    exact ini (inl_mem_disjSum.mp yes) (same.symm ▸ (inl_mem_disjSum.mp no))
  · have pos := key_pos right (j := l) w
    rw [← eq] at pos
    exact Nat.lt_irrefl _ pos
  · have pos := key_pos left (j := j) v
    rw [eq] at pos
    exact Nat.lt_irrefl _ pos
  obtain ⟨x,u⟩ := v
  obtain ⟨y,a⟩ := w
  rw [key_of left u,key_of right a,Prod.mk.injEq] at eq
  obtain ⟨rfl,same⟩ := eq
  rw [Fin.ext_iff,index_eq (issued_le left u),index_eq (issued_le right a)] at same
  exact rows j (inr_mem_disjSum.mp yes) l (inr_mem_disjSum.mp no) x u a same

theorem of_equal_counts (ini : Disjoint (Cuts.initial hh i r) (LeafChoice.blocked k t))
    (order : TracePlan.Ordered i r)
    (same : ∀ x, atSlot r i x = atSlot t i x) : compatible hh k i r t := by
  refine ⟨ini,?_⟩
  intro j hj l hl x up rot
  obtain ⟨b,issue,eq⟩ := need_eq left one hj
    (by rw [left.ordered_rows one.2.2 order]; simp)
  obtain ⟨y,issue',ne⟩ := held_ne right two hl
  obtain rfl := left.log.toActual.unique _ (Nat.succ_pos _) _ _ up issue
  obtain rfl := right.log.toActual.unique _ (Nat.succ_pos _) _ _ rot issue'
  rw [eq,same]
  exact Ne.symm ne

end Ordinal

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
