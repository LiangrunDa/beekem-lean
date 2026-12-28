module

public import Proofs.BeeKEM.Security.PinsPositions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)
open CoveringArray (Agrees)

structure Layout (m q : Nat) where
  base : Coord m q → Bool
  switch : Coord m q → Option (Coord m q)

namespace Layout

variable (F : Layout m q) (s : Finset (Coord m q)) (v : CoveringArray.Row (Coord m q))

def read (r : CoveringArray.Row (Coord m q)) (a : Coord m q) : Bool :=
  match F.switch a with
  | none => F.base a
  | some x => if r x then !(F.base a) else F.base a

def need : Finset (Coord m q) := s.biUnion (fun a ↦ (F.switch a).toFinset)

theorem mem (x : Coord m q) : x ∈ F.need s ↔ ∃ a ∈ s, F.switch a = some x := by
  simp [need, eq_comm]

theorem card : (F.need s).card ≤ s.card := by
  have h := Finset.card_biUnion_le (s := s) (t := fun a ↦ (F.switch a).toFinset)
  refine h.trans ?_
  calc
    _ ≤ ∑ _a ∈ s, 1 := by
      apply Finset.sum_le_sum
      intro a _
      cases F.switch a <;> simp
    _ = s.card := by simp

def request (x : Coord m q) : Bool :=
  decide (∃ a ∈ s, F.switch a = some x ∧ v a ≠ F.base a)

theorem opened (r : CoveringArray.Row (Coord m q)) (eq : Agrees s v (F.read r))
    {x : Coord m q} (mem : x ∈ F.need s) : r x = F.request s v x := by
  apply Bool.eq_iff_iff.mpr
  simp only [request, decide_eq_true_eq]
  constructor
  · intro yes
    obtain ⟨a,ha,wire⟩ := (F.mem s x).mp mem
    refine ⟨a,ha,wire,?_⟩
    rw [← eq _ ha]
    simp [read, wire, yes]
  · rintro ⟨a,ha,wire,h⟩
    cases hx : r x with
    | true => rfl
    | false =>
      rw [← eq _ ha] at h
      simp [read, wire, hx] at h

theorem same {r u : CoveringArray.Row (Coord m q)} (eq : Agrees (F.need s) u r)
    {a : Coord m q} (ha : a ∈ s) : F.read r a = F.read u a := by
  cases wire : F.switch a with
  | none => simp [read, wire]
  | some x =>
    have on := eq x ((F.mem s x).mpr ⟨a,ha,wire⟩)
    simp [read, wire, on]

def fits : Bool := decide (Agrees s v (F.read (F.request s v)))

theorem fits_of {r : CoveringArray.Row (Coord m q)} (eq : Agrees s v (F.read r)) :
    F.fits s v = true :=
  decide_eq_true (fun a ha ↦ (F.same s (fun _ ↦ F.opened s v r eq) ha).symm.trans (eq a ha))

theorem matched {r : CoveringArray.Row (Coord m q)} (ok : F.fits s v = true)
    (eq : Agrees (F.need s) (F.request s v) r) : Agrees s v (F.read r) :=
  fun a ha ↦ (F.same s eq ha).trans (of_decide_eq_true ok a ha)

theorem fits_iff : F.fits s v = true ↔ ∃ r, Agrees s v (F.read r) :=
  ⟨fun ok ↦ ⟨_,of_decide_eq_true ok⟩, fun ⟨_,h⟩ ↦ F.fits_of s v h⟩

theorem agree_iff (r : CoveringArray.Row (Coord m q)) :
    Agrees s v (F.read r) ↔ F.fits s v = true ∧ Agrees (F.need s) (F.request s v) r :=
  ⟨fun eq ↦ ⟨F.fits_of s v eq,fun _ ↦ F.opened s v r eq⟩,
    fun h ↦ F.matched s v h.1 h.2⟩

end Layout

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing
