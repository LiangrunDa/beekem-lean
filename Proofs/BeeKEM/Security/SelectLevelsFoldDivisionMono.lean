module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionFocus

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

theorem monotone (i : Slot q) (sim : Follows t r) :
    Follows (atSlot i t) (atSlot i r) := by
  refine ⟨sim.dag,?_,fun j hit ↦ ?_⟩
  · change List.Forall₂ Phase.Weakens (t.log.map (keep i)) (r.log.map (keep i))
    have log := sim.edits
    generalize t.log = xs, r.log = ys at log ⊢
    induction log with
    | nil => exact .nil
    | cons a _ ih =>
      refine .cons ?_ ih
      cases a with
      | same => exact .same _
      | hide x c a =>
        by_cases hit : a = i.val+1
        · simpa only [keep,hit,↓reduceIte] using (Phase.Weakens.hide x c a)
        · simp only [keep,hit,↓reduceIte]
          exact .same _
  obtain ⟨eq,old⟩ := marked.mp hit
  exact marked.mpr ⟨eq,sim.asked _ old⟩

theorem length (i : Slot q) (t : Transcript (User m)) :
    (atSlot i t).log.length = t.log.length := List.length_map (keep i)

theorem views (i : Slot q) (bound : ViewBound t.log N) : ViewBound (atSlot i t).log N :=
  fun x s leak ↦ bound x s ((Phase.changes (maps i t)).exposed.mp leak)

theorem iter (i : Slot q) (t : Transcript (User m)) : atSlot i (atSlot i t) = atSlot i t := by
  have eq : keep i ∘ keep (m := m) i = keep i := by
    funext x
    cases x with
    | challenge y c a =>
      have eq : keep i (Query.challenge y c a) =
          (if a = i.val+1 then Query.challenge y c a else Query.reveal y c) := rfl
      simp only [Function.comp_apply,eq]
      split
      · exact eq.trans (ite_eq_left (by assumption))
      · rfl
    | _ => rfl
  simp [atSlot,List.map_map,eq]

end Focus

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
