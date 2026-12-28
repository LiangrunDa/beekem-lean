module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalSecurity
public import Proofs.BeeKEM.Security.PhasePath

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

structure Trim (a : Nat) (xs : List (Query (User m))) : Prop where
  head : first xs = first (untilOp a xs)
  bound : ∀ e, first xs = some e → e.1 ≤ a
  search : ∀ p : Entry m → Bool, (∀ e, p e = true → 0 < e.1 ∧ e.1 ≤ a) →
    (Roster.events xs).find? p = (Roster.events (untilOp a xs)).find? p

def Late (a : Nat) (xs : List (Query (User m))) : Prop :=
  ∀ p : Entry m → Bool, (∀ e, p e = true → 0 < e.1 ∧ e.1 ≤ a) →
    (Roster.events xs).find? p = none

theorem Late.cons (late : Late a xs) (away : ∀ e, Roster.item x = some e → e.1 = 0 ∨ a < e.1) :
    Late a (x :: xs) := by
  intro p hp
  simp only [Roster.events,List.filterMap_cons]
  cases eq : Roster.item x with
  | none => exact late p hp
  | some e =>
    have miss : ¬ p e = true := by
      intro yes
      rcases away e eq with z|hi
      · exact (hp _ yes).1.ne' z
      exact hi.not_ge (hp _ yes).2
    simp only [List.find?_cons,Bool.eq_false_iff.mpr miss]
    exact late p hp

theorem Late.trim (late : Late a xs) (pos : 0 < a)
    (hit : ∃ e, Roster.item x = some (a,e)) : Trim a (x :: xs) := by
  obtain ⟨e,he⟩ := hit
  constructor
  · simp [first,untilOp,Roster.events,he,pos]
  · simp only [first,Roster.events,List.filterMap_cons,he,List.find?_cons,decide_eq_true pos]
    rintro z hz
    exact Option.some.inj hz ▸ le_rfl
  intro p hp
  have eq := late p hp
  unfold Roster.events at eq
  simp [untilOp,Roster.events,he,List.find?_cons,eq]

theorem Trim.cons (tail : Trim a xs) (low : ∀ e, Roster.item x = some e → e.1 < a) :
    Trim a (x :: xs) := by
  have diff : (Roster.item x).map Prod.fst ≠ some a := by
    cases eq : Roster.item x with
    | none => exact fun bad ↦ nomatch bad
    | some e => exact fun bad ↦ (low _ eq).ne (Option.some.inj bad)
  have head := tail.head
  have bound := tail.bound
  unfold first Roster.events at head bound
  constructor
  · simp only [untilOp,ite_eq_right diff,first,Roster.events,List.filterMap_cons]
    cases Roster.item x <;> simp only [List.find?_cons,head]
  · simp only [first,Roster.events,List.filterMap_cons]
    cases eq : Roster.item x with
    | none => exact bound
    | some e =>
      simp only [List.find?_cons]
      split
      · rintro z hz
        exact Option.some.inj hz ▸ (low e eq).le
      exact bound
  intro p hp
  have eq := tail.search p hp
  unfold Roster.events at eq
  simp only [untilOp,ite_eq_right diff,Roster.events,List.filterMap_cons]
  cases Roster.item x <;> simp only [List.find?_cons,eq]

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
