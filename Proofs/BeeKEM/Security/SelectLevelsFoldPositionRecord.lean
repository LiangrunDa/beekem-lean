module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPosition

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

theorem unchanged {b : Target.Choice m q} (ok : Target.At b j qs) :
    slice b.2.2.2.val j qs = qs := by
  induction qs generalizing j with
  | nil => rfl
  | cons y ys ih =>
    have tail : Target.At b (j+1) ys := by
      intro pre x c l post eq
      have h := ok (y :: pre) x c l post (congrArg (y :: ·) eq)
      exact ⟨h.1,h.2.1,h.2.2.1,by
        have pos := h.2.2.2
        rw [List.length_cons] at pos
        omega⟩
    rw [slice,ih tail]
    cases y with
    | challenge x c l =>
      have pos : j = b.2.2.2.val := (ok [] x c l ys rfl).2.2.2
      simp [windowEntry,pos]
    | _ => rfl

def record (p : Nat) (t : Transcript (User m)) : Transcript (User m) :=
  ⟨t.dag,slice p 0 t.log,true,false⟩

theorem recovered {b : Target.Choice m q} (ok : Target.At b 0 t.log) (yes : t.guess = true) :
    record b.2.2.2.val t = Public.visible t := by
  simp only [record,unchanged ok,Public.visible,yes]

theorem match_record (sim : Follows t r) (hit : Screen.Marked a (record p r)) :
    record p t = record p r := by
  obtain ⟨y,c,ask⟩ := hit.1
  simp only [record,sim.dag,equal sim.edits ask]

theorem length (p : Nat) (t : Transcript (User m)) :
    (record p t).log.length = t.log.length :=
  (edits p 0 t.log).length_eq.symm

theorem views (p : Nat) (bound : ViewBound t.log N) : ViewBound (record p t).log N :=
  fun x s leak ↦ bound x s ((Phase.changes (edits p 0 t.log)).exposed.mp leak)

theorem mem (hit : Query.challenge x c a ∈ slice p j qs) :
    Query.challenge x c a ∈ qs := by
  induction qs generalizing j with
  | nil => contradiction
  | cons y ys ih =>
    rw [slice,List.mem_cons,windowEntry_hit] at hit
    exact hit.elim (fun h ↦ h.1 ▸ List.mem_cons_self) (fun h ↦ List.mem_cons_of_mem _ (ih h))

theorem follows (p : Nat) (t : Transcript (User m)) : Follows t (record p t) := by
  refine ⟨rfl,edits p 0 _,?_⟩
  rintro a ⟨⟨x,c,ask⟩,y,up⟩
  exact ⟨⟨x,c,mem ask⟩,y,(Phase.changes (edits p 0 t.log)).update.mp up⟩

end Position

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
