module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionSingle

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

theorem unique {b : Nat} (left : Screen.Marked a (record p t))
    (right : Screen.Marked b (record p t)) : a = b := by
  obtain ⟨u,d,one⟩ := left.1
  obtain ⟨v,e,two⟩ := right.1
  obtain ⟨l,s,h,hl⟩ := location one
  obtain ⟨r,w,g,hr⟩ := location two
  have eq := List.append_inj_right (h.symm.trans g) (Nat.add_left_cancel (hl.trans hr.symm))
  exact Nat.succ.inj (Query.challenge.inj (List.cons.inj eq).1).2.2

theorem twice {l : Nat} (hit : Query.challenge x c a ∈ slice l j (slice p j qs)) :
    l = p := by
  induction qs generalizing j with
  | nil => contradiction
  | cons y ys ih =>
    rw [slice,slice,List.mem_cons,windowEntry_hit,eq_comm,windowEntry_hit] at hit
    rcases hit with ⟨⟨_,_,_⟩,_,_⟩|later
    · omega
    exact ih later

theorem nested {l : Nat} (hit : Screen.Marked a (record l (record p t))) :
    l = p ∧ record l (record p t) = record p t := by
  obtain ⟨u,d,ask⟩ := hit.1
  obtain rfl := twice ask
  exact ⟨rfl,(match_record (follows _ _) hit).symm⟩

theorem mono_slice (log : List.Forall₂ Weakens qs ys) :
    List.Forall₂ Weakens (slice p j qs) (slice p j ys) := by
  induction log generalizing j with
  | nil => exact .nil
  | cons e _ ih =>
    refine .cons ?_ ih
    cases e with
    | same => exact .same _
    | hide =>
      simp only [windowEntry]
      split
      · exact .hide _ _ _
      exact .same _

theorem monotone (p : Nat) (sim : Follows t r) :
    Follows (record p t) (record p r) := by
  refine ⟨sim.dag,mono_slice sim.edits,?_⟩
  intro a mark
  rwa [match_record sim mark]

end Position

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
