module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionPass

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

namespace Focus

variable {x : User m} {c a : Nat}

def keep (i : Slot q) : Query (User m) → Query (User m)
  | .challenge x c a => if a = i.val+1 then .challenge x c a else .reveal x c
  | r => r

def atSlot (i : Slot q) (t : Transcript (User m)) := { t with log := t.log.map (keep i) }

theorem weak (i : Slot q) (r : Query (User m)) : Phase.Weakens r (keep i r) := by
  cases r with
  | challenge =>
    rw [keep]
    split
    · exact .same _
    · exact .hide _ _ _
  | _ => exact .same _

theorem maps (i : Slot q) (t : Transcript (User m)) :
    List.Forall₂ Phase.Weakens t.log (atSlot i t).log := by
  change List.Forall₂ Phase.Weakens t.log (t.log.map _)
  induction t.log with
  | nil => exact .nil
  | cons q _ ih => exact .cons (weak i q) ih

theorem ask :
    Query.challenge x c a ∈ (atSlot i t).log ↔ a = i.val+1 ∧ Query.challenge x c a ∈ t.log := by
  constructor
  · rintro h
    obtain ⟨s,mem,eq⟩ := List.mem_map.mp h
    cases s with
    | challenge =>
      rw [keep] at eq
      split at eq
      next same =>
        obtain ⟨rfl,rfl,rfl⟩ := Query.challenge.inj eq
        exact ⟨same,mem⟩
      contradiction
    | _ => contradiction
  rintro ⟨rfl,mem⟩
  exact List.mem_map.mpr ⟨_,mem,by simp [keep]⟩

theorem marked : Screen.Marked a (atSlot i t) ↔ a = i.val ∧ Screen.Marked a t := by
  have up : IsUpdate (atSlot i t).log (a+1) ↔ IsUpdate t.log (a+1) :=
    exists_congr fun _ ↦ (Phase.changes (maps i t)).update
  simp only [Screen.Marked,up,ask,Nat.succ.injEq,exists_and_left,and_assoc]

theorem follows (i : Slot q) (t : Transcript (User m)) : Follows t (atSlot i t) :=
  ⟨rfl,maps i t,fun _ yes ↦ (marked.mp yes).2⟩

theorem fixed {b : Target.Choice m q} (yes : Target.At b 0 t.log) :
    atSlot b.2.2.1 t = t := by
  have eq : t.log.map (keep b.2.2.1) = t.log := by
    conv_rhs => rw [← List.map_id t.log]
    apply List.map_congr_left
    intro s mem
    cases s with
    | challenge => simp only [keep,ite_eq_left (yes.index mem).2.2,id_eq]
    | _ => rfl
  simp [atSlot,eq]

end Focus

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
