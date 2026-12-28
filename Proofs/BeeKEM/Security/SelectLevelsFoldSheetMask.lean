module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkAll
public import Proofs.BeeKEM.Security.SelectLevelsReceiptDirectory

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

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

def Static (p : Flags m) : Prop := ∀ z e x y, p z x e = p z y e

def single (p : Flags m) (q : Nat → Nat) : Folded.Masks m q where
  size _ := 1
  poly := PolyBound.const 1
  entry z _ _ := ⟨fun _ ↦ false,fun j ↦ p z 0 (j.val+1)⟩

theorem sheet_static (m : Nat → Nat) (i : Automatic.Cuts q) (d : Indices q L) :
    Static (sheet m i d) := Automatic.sheet_eq i d

theorem static_at {p : Flags m} (fixed : Static p) (z k : Nat)
    (t : Transcript (User (m z))) (j : Fin ((single p q).size z)) :
    (single p q).entry z k j = (Instant.keep (p z) (q z)).atLog t := by
  let f := fun a : Slot (q z) ↦ Online.Adaptive.Ordinal.author t a
  exact congrArg (fun g ↦ (⟨fun _ ↦ false,g⟩ : Mask (m z) (q z)))
    (funext fun a ↦ fixed z (a.val+1) 0 (f a))

theorem static_miss {p : Flags m} (fixed : Static p)
    (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) :
    (single p q).missed d = (Reads.book pm pq p).missed d := by
  funext z k t
  apply propext
  apply and_congr_right
  intro _
  apply not_congr
  change (∃ j, Covers ((single p q).entry z k j) _ _ _ _) ↔
    (∃ _ : Fin 1, Covers ((Instant.keep (p z) (q z)).atLog t) _ _ _ _)
  exact exists_congr fun j ↦ by rw [static_at fixed z k t j]

def listed (q L : Nat → Nat) (p : Flags m) :=
  ∃ (i : Automatic.Cuts q) (d : Indices q L), p = sheet m i d

theorem listed.static {p : Flags m} (ok : listed q L p) : Static p := by
  obtain ⟨i,d,rfl⟩ := ok
  exact sheet_static m i d

noncomputable def sheets (q L : Nat → Nat) (z : Nat) := (q z+1) * FilterBook.count (q z) (L z)

theorem sheets_poly (pq : PolyBound q) (pL : PolyBound L) : PolyBound (sheets q L) :=
  (pq.add (PolyBound.const 1)).mul (FilterBook.count_poly pq pL)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
