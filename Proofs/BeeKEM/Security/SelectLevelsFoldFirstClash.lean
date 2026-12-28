module

public import Proofs.BeeKEM.Security.SelectLevelsFoldClassesTest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace Conflict

open TracePlan (chosen required)
open Neighborhood (Coord)
open Wide.Select.Meter (first_value first_steps)

abbrev Index (m q : Nat) := Fin ((m+1)+(q+1))
abbrev Choice (m q : Nat → Nat) := ∀ z, Index (m z) (q z)

def address {m q : Nat} (a : Index m q) : Coord m q := finSumFinEquiv.symm a

def clash (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) (a : Index (m z) (q z)) :=
  address a ∈ chosen (required (Varying.positive q z) i t) ∧
    address a ∈ Exposure.revealed (q z) k t

def first (j : Choice m q) : Many.Test m q := fun z k i t ↦
  Native.present (height q z) i t ∧ clash (m := m) (q := q) z k i t (j z) ∧
    ∀ a, a < j z → ¬ clash (m := m) (q := q) z k i t a

variable {i : Slot (q z)} {t : Transcript (User (m z))}

theorem iff_clash : CountTests.denied m q z k i t ↔ Native.present (height q z) i t ∧
    ∃ a, clash (m := m) (q := q) z k i t a := by
  rw [CountTests.denied_iff]
  constructor
  · rintro ⟨M,found,b,yes,no⟩
    obtain ⟨_,rfl⟩ := AncestorCheck.recovered (Varying.positive q z) found
    refine ⟨Option.isSome_iff_exists.mpr ⟨_,found⟩,finSumFinEquiv b,?_⟩
    simpa only [clash,address,Equiv.symm_apply_apply] using And.intro yes no
  rintro ⟨present,a,ok⟩
  obtain ⟨M,found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨_,rfl⟩ := AncestorCheck.recovered (Varying.positive q z) found
  exact ⟨_,found,address a,ok⟩

def probe (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) (a : Index (m z) (q z)) :
    Tick Bool :=
  let x := Cuts.necessary (Varying.positive q z) i t (address a)
  let y := Cuts.forbidden k t (address a)
  ⟨x.value && y.value,x.steps + y.steps + 2⟩

theorem probe_iff (pres : Native.present (height q z) i t) (a : Index (m z) (q z)) :
    (probe (m := m) (q := q) z k i t a).value = true ↔ clash (m := m) (q := q) z k i t a := by
  simp only [probe,Bool.and_eq_true,Native.Pricing.needed _ pres,Cuts.forbidden_iff,clash]

def scan (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) :=
  Wide.Select.Meter.first (probe (m := m) (q := q) z k i t) (List.finRange ((m z+1)+(q z+1)))

theorem found (no : CountTests.denied m q z k i t) :
    ∃ a, (scan (m := m) (q := q) z k i t).value = some a ∧
      clash (m := m) (q := q) z k i t a ∧
      ∀ b, b < a → ¬ clash (m := m) (q := q) z k i t b := by
  obtain ⟨pres,x,hit⟩ := iff_clash.mp no
  rw [scan,first_value]
  cases eq : (List.finRange ((m z+1)+(q z+1))).find?
      (fun a ↦ (probe (m := m) (q := q) z k i t a).value) with
  | none => exact (Instant.Priority.off_of_none eq x ((probe_iff pres x).mpr hit)).elim
  | some a =>
    have best := Instant.Priority.least_of_find eq
    exact ⟨a,rfl,(probe_iff pres a).mp best.1,
      fun b lt bad ↦ best.2 b lt ((probe_iff pres b).mpr bad)⟩

end Conflict

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
