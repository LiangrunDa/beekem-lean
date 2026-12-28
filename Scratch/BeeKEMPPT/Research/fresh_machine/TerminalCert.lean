module

public import Mathlib.Data.Finset.Card

@[expose] public section
namespace BeeKEM.TerminalCert

open Finset

variable {I : Type} [DecidableEq I]

structure Patch (I : Type) where
  keys : Finset I
  val : I → Bool

def fits (w : I → Bool) (D : Finset I) (p : Patch I) : Bool :=
  decide (∀ i ∈ p.keys, i ∈ D → w i = p.val i)

def pick (L : List (Patch I)) (w : I → Bool) (D : Finset I) : Option (Patch I) :=
  L.find? (fits w D)

def scan (L : List (Patch I)) (w : I → Bool) : ℕ → Finset I → Finset I
  | 0, D => D
  | r+1, D =>
    match pick L w D with
    | none => D
    | some p => scan L w r (D ∪ p.keys)

def readout (L : List (Patch I)) (w : I → Bool) (r : ℕ) : Bool :=
  (pick L w (scan L w r ∅)).isNone

theorem monotone_scan (L : List (Patch I)) (w : I → Bool) (r : ℕ) (D : Finset I) :
    D ⊆ scan L w r D := by
  induction r generalizing D with
  | zero => exact Subset.rfl
  | succ r ih =>
    rw [scan]
    split
    · exact Subset.rfl
    · exact Subset.trans subset_union_left (ih _)

theorem queried_le {L : List (Patch I)} {d : ℕ} (cost : ∀ p ∈ L, #p.keys ≤ d)
    (w : I → Bool) (r : ℕ) (D : Finset I) :
    #(scan L w r D) ≤ #D + r * d := by
  induction r generalizing D with
  | zero => simp [scan]
  | succ r ih =>
    rw [scan, Nat.succ_mul]
    cases e : pick L w D with
    | none => exact Nat.le_add_right _ _
    | some p =>
      have hp : p ∈ L := List.mem_of_find?_eq_some e
      have h := card_union_le D p.keys
      have q := cost p hp
      exact (ih _).trans (by omega)

theorem pick_same (L : List (Patch I)) {v w : I → Bool} {D : Finset I}
    (h : ∀ i ∈ D, v i = w i) : pick L v D = pick L w D := by
  have a : fits v D = fits w D := by
    funext p
    unfold fits
    apply decide_eq_decide.mpr
    exact ⟨fun t i hi hd => (h i hd).symm.trans (t i hi hd),
      fun t i hi hd => (h i hd).trans (t i hi hd)⟩
  unfold pick
  rw [a]

theorem scan_same (L : List (Patch I)) {v w : I → Bool} (r : ℕ) (D : Finset I)
    (h : ∀ i ∈ scan L w r D, v i = w i) : scan L v r D = scan L w r D := by
  induction r generalizing D with
  | zero => rfl
  | succ r ih =>
    have eq := pick_same (v := v) (w := w) (D := D) L
      (fun i hi => h i (monotone_scan L w _ _ hi))
    rw [scan, eq, scan]
    rw [scan] at h
    cases e : pick L w D with
    | none => rfl
    | some p =>
      rw [e] at h
      exact ih _ h

theorem readout_same (L : List (Patch I)) {v w : I → Bool} {r : ℕ}
    (h : ∀ i ∈ scan L w r ∅, v i = w i) :
    readout L v r = readout L w r := by
  unfold readout
  rw [scan_same L r ∅ h, pick_same L h]

theorem zero {L : List (Patch I)} {p : Patch I} {w : I → Bool}
    (hp : p ∈ L) (hw : ∀ i ∈ p.keys, w i = p.val i) (r : ℕ) :
    readout L w r = false := by
  have yes (D : Finset I) : fits w D p = true := decide_eq_true (fun i hi _ => hw i hi)
  unfold readout
  cases e : pick L w (scan L w r ∅) with
  | some => rfl
  | none => exact False.elim (List.find?_eq_none.mp e p hp (yes _))

theorem one_aux {L : List (Patch I)} {w : I → Bool} {S : Finset I}
    (hit : ∀ p ∈ L, ∃ i ∈ p.keys, i ∈ S ∧ w i ≠ p.val i)
    (r : ℕ) (D : Finset I) (room : #(S \ D) ≤ r) :
    pick L w (scan L w r D) = none := by
  have drop (D : Finset I) (p : Patch I) (e : pick L w D = some p) :
      #(S \ (D ∪ p.keys)) < #(S \ D) := by
    obtain ⟨i,hi,hs,hn⟩ := hit p (List.mem_of_find?_eq_some e)
    have ok : ∀ j ∈ p.keys, j ∈ D → w j = p.val j :=
      of_decide_eq_true (show fits w D p = true from List.find?_some e)
    have out : i ∉ D := fun h => hn (ok i hi h)
    apply card_lt_card
    refine ⟨fun j hj => ?_, fun sub => ?_⟩
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
        fun hd => (mem_sdiff.mp hj).2 (mem_union_left _ hd)⟩
    · exact (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨hs,out⟩))).2 (mem_union_right _ hi)
  induction r generalizing D with
  | zero =>
    rw [scan]
    cases e : pick L w D with
    | none => rfl
    | some p =>
      have h := drop D p e
      omega
  | succ r ih =>
    rw [scan]
    cases e : pick L w D with
    | none => exact e
    | some p =>
      have h := drop D p e
      exact ih _ (by omega)

theorem one {L : List (Patch I)} {w : I → Bool} {S : Finset I} {r : ℕ}
    (hit : ∀ p ∈ L, ∃ i ∈ p.keys, i ∈ S ∧ w i ≠ p.val i) (size : #S ≤ r) :
    readout L w r = true := by
  unfold readout
  rw [one_aux hit r ∅ (by simpa using size)]
  rfl

end BeeKEM.TerminalCert
