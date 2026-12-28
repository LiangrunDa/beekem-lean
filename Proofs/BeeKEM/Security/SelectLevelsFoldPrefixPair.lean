module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixLock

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

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

variable {C : Policy m q} {X : Transcript (User m) → Prop}

def agrees (hh : 0 < h) (k : Nat) (i : Slot q) (r t : Transcript (User m)) : Prop :=
  Disjoint (Cuts.initial hh i r) (LeafChoice.blocked k t) ∧
  ∀ j ∈ Cuts.old hh i r, j ∈ Cuts.held k i t → word (j.val+1) r ≠ word (j.val+1) t

def Compatible (hh : 0 < h) (k : Nat) (i : Slot q) (X : Transcript (User m) → Prop) : Prop :=
  ∀ r, X r → ∀ t, X t → agrees hh k i r t

def Real (hh : 0 < h) (k : Nat) (i : Slot q) (X : Transcript (User m) → Prop) : Prop :=
  ∀ t, X t → Replay.RealLog q hh k t ∧ Screen.Accept k i.val t

theorem self_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    agrees hh k i t t ↔ Cuts.Full hh k i t := by
  rw [agrees,Cuts.full_iff run hit,disjoint_left (s := Cuts.old hh i t)]
  simp only [ne_eq,not_true_eq_false,imp_false]

theorem of_correct (left : Replay.RealLog q hh k r) (right : Replay.RealLog q hh k t)
    (one : Correct hh k i C r) (two : Correct hh k i C t) : agrees hh k i r t := by
  refine ⟨disjoint_left.mpr fun b yes no ↦ Bool.noConfusion ((one.on b yes).symm.trans
    (two.off b no)),?_⟩
  intro j yes no eq
  have same := C.past j r t (joint_of_word left right (Nat.succ_pos _) eq)
  exact Bool.noConfusion ((one.yes j yes).symm.trans (same.trans (two.no j no)))

noncomputable def start (hh : 0 < h) (i : Slot q) (X : Transcript (User m) → Prop)
    (b : User m) : Bool := by
  classical
  exact decide (∃ r, X r ∧ b ∈ Cuts.initial hh i r)

theorem start_iff {b : User m} :
    start hh i X b = true ↔ ∃ r, X r ∧ b ∈ Cuts.initial hh i r := by
  classical
  exact decide_eq_true_iff

noncomputable def unionRule (hh : 0 < h) (i : Slot q) (X : Transcript (User m) → Prop) :
    Policy m q := by
  classical
  exact {
    initial := start hh i X
    rows t j := decide (∃ r, X r ∧ j ∈ Cuts.old hh i r ∧ word (j.val+1) r = word (j.val+1) t)
    past := fun j t r eq ↦ by simp only [word_eq eq] }

theorem union_correct (ok : Compatible hh k i X) (mem : X t) :
    Correct hh k i (unionRule hh i X) t := by
  classical
  refine ⟨fun b yes ↦ start_iff.mpr ⟨t,mem,yes⟩,?_,fun j yes ↦ decide_eq_true
    (show ∃ r, X r ∧ j ∈ Cuts.old hh i r ∧ word (j.val+1) r = word (j.val+1) t from
      ⟨t,mem,yes,rfl⟩),?_⟩
  · intro b no
    rw [← Bool.not_eq_true]
    intro on
    obtain ⟨r,x,yes⟩ := start_iff.mp on
    exact disjoint_left.mp (ok r x t mem).1 yes no
  intro j no
  simp only [unionRule,decide_eq_false_iff_not]
  rintro ⟨r,x,yes,eq⟩
  exact (ok r x t mem).2 j yes no eq

theorem possible_iff (real : Real hh k i X) :
    (∃ C : Policy m q, ∀ t, X t → Covers (C.atLog t) hh k i t) ↔ Compatible hh k i X := by
  constructor
  · rintro ⟨C,all⟩ r x t y
    exact of_correct (real _ x).1 (real _ y).1 (correct_of (all r x)) (correct_of (all t y))
  intro ok
  exact ⟨lock i (unionRule hh i X),fun t x ↦
    (lock_iff (real _ x).1 (real _ x).2).mpr (union_correct ok x)⟩

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
