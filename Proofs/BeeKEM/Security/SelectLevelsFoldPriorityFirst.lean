module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityRow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Instant

open Agreement
open Phase.Private.Single

open Finset
open AncestorCheck (age linked clash Report Cause Token Missing)
open TracePlan (required stale recent extra)
open Timing (EntryLog)

variable {p : Rule (User m)} {t : Transcript (User m)} {s : View} {x : User m}
    {hh : 0 < h} {i j : Slot q} {e : Nat} {a : Token m q}

namespace Priority

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits)
open Wide.Select.Meter (first_steps first_value)
open AncestorCheck (probe probe_iff probe_steps probeFee probe_poly allowed)
variable {M : Profile m q} {R : Tables m} {N : Nat}

abbrev Key (m q : Nat) := User m ⊕ Slot q

def First (hh : 0 < h) (p : Rule (User m)) (i : Slot q) (t : Transcript (User m)) :
    Key m q → Prop
  | .inl b => (required hh i t).initial b = true ∧
      ∀ a, a < b → (required hh i t).initial a ≠ true
  | .inr r => (∀ a, (required hh i t).initial a ≠ true) ∧
      (∃ b, OldRead hh p i t b r) ∧ ∀ u, u < r → ∀ b, ¬ OldRead hh p i t b u

theorem First.unique {a b : Key m q} (ha : First hh p i t a) (hb : First hh p i t b) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      exact congrArg Sum.inl (le_antisymm (le_of_not_gt fun gt ↦ ha.2 b gt hb.1)
        (le_of_not_gt fun gt ↦ hb.2 a gt ha.1))
    | inr b => exact (hb.1 a ha.1).elim
  | inr a =>
    cases b with
    | inl b => exact (ha.1 b hb.1).elim
    | inr b =>
      obtain ⟨x,hx⟩ := ha.2.1
      obtain ⟨y,hy⟩ := hb.2.1
      exact congrArg Sum.inr (le_antisymm (le_of_not_gt fun gt ↦ ha.2.2 b gt y hy)
        (le_of_not_gt fun gt ↦ hb.2.2 a gt x hx))

theorem least_of_find {f : Fin N → Bool} {b : Fin N}
    (yes : (List.finRange N).find? f = some b) :
    f b = true ∧ ∀ a, a < b → f a ≠ true := by
  obtain ⟨on,r,lt,eq,prior⟩ := List.find?_eq_some_iff_getElem.mp yes
  rw [List.getElem_finRange] at eq
  subst b
  refine ⟨on,fun a early ↦ ?_⟩
  have off := prior a.val early
  rw [List.getElem_finRange] at off
  change (!f a) = true at off
  intro same
  simp [same] at off

theorem off_of_none {f : Fin N → Bool} (no : (List.finRange N).find? f = none) :
    ∀ b, f b ≠ true :=
  fun b ↦ List.find?_eq_none.mp no b (List.mem_finRange b)

def lookup (R : Tables m) (g : DAG) (M : Profile m q) (i : Slot q) : Tick (Key m q) :=
  let ini := Meter.first (fun b ↦ ⟨M.initial b,2⟩) (List.finRange (m+1))
  let pos := Meter.first (row R g M i) (List.finRange (q+1))
  ⟨match ini.value with
   | some b => .inl b
   | none => .inr (pos.value.getD 0),
    ini.steps+pos.steps+(m+1)*2+(q+1)*2+6⟩

end Priority

end Instant

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
