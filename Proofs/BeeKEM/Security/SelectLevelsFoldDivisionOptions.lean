module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionMono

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_value first_steps)
open Survives (Property)
open Survives.Focus (atSlot)

structure Options (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  pos : ∀ z, 0 < size z
  rule : ∀ z, Nat → Fin (size z) → Property (m z)
  run : ∀ z, Nat → Fin (size z) → Transcript (User (m z)) → Tick Bool
  eval : ∀ z k a t, (run z k a t).value = true ↔ (rule z k a).holds t
  cheap : ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ a t,
    t.log.length ≤ q z+1 → ViewBound t.log (q z+1) → (run z k a t).steps ≤ p z

namespace Options

variable (F : Options m q)

abbrev Choices := ∀ z, Fin (F.size z)

def useOne (j : F.Choices) : Condition m q where
  rule z k := F.rule z k (j z)
  test := ⟨fun z k ↦ F.run z k (j z),by
    obtain ⟨p,pp,fee⟩ := F.cheap
    exact ⟨_,pp,fun z k pos ↦ fee z k pos (j z)⟩⟩
  eval z k := F.eval z k (j z)

def probe (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) :
    Tick (Option (Fin (F.size z))) :=
  let r := Wide.Select.Meter.first (fun a ↦ F.run z k a (atSlot i t)) (List.finRange (F.size z))
  ⟨r.value,scanBound t.log.length 8 + 4*F.size z + r.steps + 5⟩

theorem probe_iff (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) :
    (F.probe z k i t).value.isSome = true ↔ ∃ a, (F.rule z k a).holds (atSlot i t) := by
  simp only [probe,Wide.Select.Meter.first_value,List.find?_isSome,List.mem_finRange,true_and,F.eval]

def label (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) :=
  (F.probe z k i t).value.getD ⟨0,F.pos z⟩

theorem found {i : Slot (q z)} {t : Transcript (User (m z))}
    (yes : ∃ a, (F.rule z k a).holds (atSlot i t)) :
    (F.rule z k (F.label z k i t)).holds (atSlot i t) := by
  obtain ⟨a,eq⟩ := Option.isSome_iff_exists.mp ((F.probe_iff z k i t).mpr yes)
  rw [label,eq,Option.getD_some,← F.eval]
  rw [probe] at eq
  simp only [Wide.Select.Meter.first_value] at eq
  have pass := List.find?_some eq
  exact pass

end Options

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
