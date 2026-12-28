module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRequestPass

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

theorem repeat_slice (p j : Nat) (qs : List (Query (User m))) :
    slice p j (slice p j qs) = slice p j qs := by
  induction qs generalizing j with
  | nil => rfl
  | cons y ys ih =>
    rw [slice,slice,ih]
    cases y with
    | challenge =>
      by_cases ok : p ≤ j ∧ j < p+1 <;> simp only [windowEntry,ok,and_self,↓reduceIte]
    | _ => rfl

theorem repeat_record (p : Nat) (t : Transcript (User m)) :
    record p (record p t) = record p t := by
  simp only [record,repeat_slice]

end Position

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
