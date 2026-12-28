module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionGoal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

open Storage.Many (Follows)

namespace Position

open Phase (Weakens windowEntry windowEntry_weakens windowEntry_hit)

variable {p a c : Nat} {x : User m} {qs ys : List (Query (User m))}

def slice (p : Nat) : Nat → List (Query (User m)) → List (Query (User m))
  | _, [] => []
  | j, y :: ys => windowEntry p (p+1) j y :: slice p (j+1) ys

theorem edits (p j : Nat) (qs : List (Query (User m))) :
    List.Forall₂ Weakens qs (slice p j qs) := by
  induction qs generalizing j with
  | nil => exact .nil
  | cons y _ ih => exact .cons (windowEntry_weakens ..) (ih _)

theorem lower (hit : Query.challenge x c a ∈ slice p j qs) : j ≤ p := by
  induction qs generalizing j with
  | nil => contradiction
  | cons y ys ih =>
    rw [slice,List.mem_cons,windowEntry_hit] at hit
    rcases hit with ⟨_,_,lt⟩|tail
    · exact Nat.le_of_lt_succ lt
    exact Nat.le_of_succ_le (ih tail)

theorem hidden {y v : Query (User m)} (edit : Weakens y v) (ne : p ≠ j) :
    windowEntry p (p+1) j y = windowEntry p (p+1) j v := by
  have off : ¬ (p ≤ j ∧ j < p+1) := by omega
  cases edit with
  | same => rfl
  | hide => simp only [windowEntry,off,↓reduceIte]

theorem past (log : List.Forall₂ Weakens qs ys) (lt : p < j) :
    slice p j qs = slice p j ys := by
  induction log generalizing j with
  | nil => rfl
  | cons e _ ih => rw [slice,slice,hidden e lt.ne,ih (Nat.lt_succ_of_lt lt)]

theorem equal (log : List.Forall₂ Weakens qs ys) (hit : Query.challenge x c a ∈ slice p j ys) :
    slice p j qs = slice p j ys := by
  induction log generalizing j with
  | nil => contradiction
  | cons e tail ih =>
    rw [slice,List.mem_cons,windowEntry_hit] at hit
    rcases hit with ⟨rfl,le,lt⟩|ask
    · rw [slice,slice,past tail (p := p) (j := j+1) (by omega)]
      cases e
      rfl
    have before : j < p := lower ask
    rw [slice,slice,hidden e before.ne',ih ask]

end Position

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
