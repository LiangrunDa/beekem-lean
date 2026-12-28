module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareRate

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

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

def eligible (m q : Nat → Nat) : Event m q := fun z k x ↦
  Game.Accept k true x.2 ∧ ∃ i : Slot (q z), Screen.Marked i.val (record x.1.val x.2) ∧
    Native.present (height q z) i (record x.1.val x.2)

def pays (z k : Nat) (e : Reach.Entry (m z) (q z)) (x : Point (m z) (q z)) :=
  ∃ i : Slot (q z), Screen.Marked i.val (record x.1.val x.2) ∧
    Covers (e.policy.atLog (record x.1.val x.2)) (Varying.positive q z) k i (record x.1.val x.2)

def entry (B : Policies.Rules m q) (z k : Nat) (a : Fin (B.size z)) : Reach.Entry (m z) (q z) :=
  ⟨B.entry z k a,B.read z k a⟩

def missedBy (B : Policies.Rules m q) : Event m q := fun z k x ↦
  eligible m q z k x ∧ ¬ ∃ a, pays z k (entry B z k a) x

def caught (u : Event m q) (c : Solo m q) : Event m q := fun z k x ↦
  u z k x ∧ pays z k (c.atWindow z k) x

theorem missed_iff (B : Policies.Rules m q) (p : Slot (q z)) (t : Transcript (User (m z))) :
    missedBy B z k (p,t) ↔ Game.Accept k true t ∧ ∃ i : Slot (q z),
      Screen.Marked i.val (record p.val t) ∧ OriginalBudget.missing B z k i (record p.val t) := by
  constructor
  · rintro ⟨⟨yes,i,ask,present⟩,no⟩
    exact ⟨yes,i,ask,present,fun ⟨a,paid⟩ ↦ no ⟨a,i,ask,paid⟩⟩
  rintro ⟨yes,i,ask,present,no⟩
  refine ⟨⟨yes,i,ask,present⟩,?_⟩
  rintro ⟨a,j,hit,paid⟩
  obtain rfl : i = j := Fin.ext (Survives.Position.unique ask hit)
  exact no ⟨a,paid⟩

theorem any_missed (B : Policies.Rules m q) :
    anyAt (missedBy B) = Many.someSlot (uncovered B) := by
  funext z k t
  apply propext
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨yes,i,ask,miss⟩ := (missed_iff B p t).mp h
    exact ⟨i,⟨yes,(Survives.Position.follows _ _).asked _ ask⟩,p,ask,miss⟩
  rintro ⟨i,⟨yes,_⟩,p,ask,miss⟩
  exact ⟨p,(missed_iff B p t).mpr ⟨yes,i,ask,miss⟩⟩

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
