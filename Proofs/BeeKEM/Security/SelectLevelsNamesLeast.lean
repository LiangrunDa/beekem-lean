module

public import Proofs.BeeKEM.Security.SelectLevelsNamesLabels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan

open HeaderLog

variable (eq : Same f (i.val+1) t r) (first : Replay.RealLog q hh k t)
    (second : Replay.RealLog q hh k' r) (one : IsUpdate t.log (i.val+1))
    (two : IsUpdate r.log (i.val+1))

include eq first second one two

theorem Same.carry :
    (Evidence.byLog q h 0 r).Valid (move f (required hh i t)) := by
  have valid := (labels_iff first (addr q h f) 0 _).mp
    (required_valid hh (Cone.feasible first one))
  apply (labels_iff second (Equiv.refl _) 0 _).mpr
  obtain ⟨ini,row⟩ := (Evidence.wallet (z := (id : Address m q h → Address m q h))).mp
    (Profile.outside_zero (move f (required hh i t)) r)
  refine ⟨ini,fun a ↦ ⟨row a,?_⟩⟩
  intro l ps found active s hs
  have mem := Cone.required_mem (a := a) first one (Nat.zero_lt_of_lt active)
  have issued : Evidence.issued r a = true := by
    by_contra off
    simp only [Evidence.view,ite_eq_right off,List.getElem?_nil] at found
    contradiction
  have issued' := Evidence.issued_iff.mpr
    ((eq.issued first second one two mem).mpr (Evidence.issued_iff.mp issued))
  simp only [Evidence.view,issued,↓reduceIte,Equiv.coe_refl,List.getElem?_map] at found
  obtain ⟨qs,get,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  apply give (f := f)
  apply (valid.2 a).2 l (qs.map (Evidence.group (addr q h f))) _ active _
    (List.mem_map.mpr ⟨p,hp,rfl⟩)
  simp only [Evidence.view,issued',↓reduceIte,eq.peers first second one two mem,
    List.getElem?_map,get,Option.map_some]

theorem Same.required_eq :
    move f (required hh i t) = required hh i r := by
  apply Contains.eq
  · exact TracePlan.least_required hh (eq.carry first second one two) (required_deep hh i t).ge
  exact move_contains (TracePlan.least_required hh (eq.symm.carry second first two one)
    (required_deep hh i r).ge)

omit eq first second one two in
theorem keep_eq (same : alike (i.val+1) t r) (left : Replay.RealLog q hh k t)
    (right : Replay.RealLog q hh k' r) (up : IsUpdate t.log (i.val+1))
    (up' : IsUpdate r.log (i.val+1)) : (required hh i t).keep = (required hh i r).keep := by
  obtain ⟨w,e⟩ := same
  change (move w (required hh i t)).keep = _
  exact congrArg Profile.keep (e.required_eq left right up up')

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
