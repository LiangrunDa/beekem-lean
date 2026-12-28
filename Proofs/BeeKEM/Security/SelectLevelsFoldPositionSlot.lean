module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionRecord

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

open Survives.Focus (atSlot keep)

theorem head (i : Slot q) (y : Query (User m)) :
    keep i y = Query.challenge x c a ↔ a = i.val+1 ∧ y = Query.challenge x c a := by
  cases y with
  | challenge =>
    rw [keep]
    split
    · exact ⟨fun e ↦ ⟨(Query.challenge.inj e).2.2 ▸ by assumption,e⟩,And.right⟩
    next h =>
      exact ⟨(fun e ↦ nomatch e),fun ⟨eq,e⟩ ↦ (h ((Query.challenge.inj e).2.2.trans eq)).elim⟩
  | _ => simp [keep]

theorem ask (i : Slot q) :
    Query.challenge x c a ∈ slice p j (qs.map (keep i)) ↔
      a = i.val+1 ∧ Query.challenge x c a ∈ slice p j qs := by
  induction qs generalizing j with
  | nil => simp [slice]
  | cons y ys ih =>
    rw [List.map_cons,slice,slice,List.mem_cons,List.mem_cons,windowEntry_hit,
      windowEntry_hit,head,ih]
    tauto

theorem marked :
    Screen.Marked a (record p (atSlot i t)) ↔ a = i.val ∧ Screen.Marked a (record p t) := by
  have up : IsUpdate (record p (atSlot i t)).log (a+1) ↔ IsUpdate (record p t).log (a+1) := by
    unfold IsUpdate
    exact exists_congr fun _ ↦ ((Phase.changes (follows p (atSlot i t)).edits).update.trans
      (Phase.changes (Focus.maps i t)).update).trans (Phase.changes (follows p t).edits).update.symm
  simp only [Screen.Marked,up]
  have hit (y : User m) (c : Nat) :
      Query.challenge y c (a+1) ∈ (record p (atSlot i t)).log ↔
        a = i.val ∧ Query.challenge y c (a+1) ∈ (record p t).log := by
    rw [← Nat.succ.injEq a i.val]
    exact ask i
  simp only [hit,exists_and_left,and_assoc]

theorem same (yes : Screen.Marked i.val (record p t)) :
    record p (atSlot i t) = record p t :=
  (match_record (Focus.follows i t) (marked.mpr ⟨rfl,yes⟩)).symm

end Position

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
