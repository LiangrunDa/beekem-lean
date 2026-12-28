module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionCheck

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

def missed (u : Test m q) : Many.Test m q := fun z k i t ↦
  ∃ p : Slot (q z), Screen.Marked i.val (record p.val t) ∧ u z k p i (record p.val t)

theorem marked {u : Test m q} {t : Transcript (User (m z))} {i : Slot (q z)}
    (no : missed u z k i t) : Screen.Marked i.val t := by
  obtain ⟨p,yes,_⟩ := no
  exact (Survives.Position.follows p.val t).asked _ yes

theorem fails (u : Test m q) (z k : Nat) (t : Transcript (User (m z))) :
    ¬ whole u z k t ↔ ∃ i : Slot (q z), Screen.Marked i.val t ∧ missed u z k i t := by
  simp only [whole,not_forall,not_not,exists_prop]
  constructor
  · rintro ⟨p,i,hit,bad⟩
    have no : missed u z k i t := ⟨p,hit,bad⟩
    exact ⟨i,marked no,no⟩
  exact fun ⟨i,_,p,hit,bad⟩ ↦ ⟨p,i,hit,bad⟩

theorem same (u : Test m q) : Transfer.projected (missed u) = missed u := by
  funext z k i t
  apply propext
  refine exists_congr fun p ↦ ?_
  rw [Survives.Position.marked]
  constructor
  · rintro ⟨⟨_,hit⟩,bad⟩
    rw [Survives.Position.same hit] at bad
    exact ⟨hit,bad⟩
  rintro ⟨hit,bad⟩
  rw [Survives.Position.same hit]
  exact ⟨⟨rfl,hit⟩,bad⟩

variable (pq : PolyBound q) (C : Check m q)

theorem report : Transfer.Reports (condition pq C) (missed C.bad) := by
  rw [← same]
  exact Transfer.reports_of (fails C.bad)

theorem excluded : Transfer.excluded (condition pq C) = Many.someSlot (missed C.bad) := by
  funext z k t
  apply propext
  change Game.Accept k true t ∧ ¬ whole C.bad z k t ↔ _
  rw [fails]
  exact ⟨fun ⟨ok,i,hit,no⟩ ↦ ⟨i,⟨ok,hit⟩,no⟩,fun ⟨i,⟨ok,hit⟩,no⟩ ↦ ⟨ok,i,hit,no⟩⟩

theorem includes : Transfer.Includes (condition pq C) (missed C.bad) := by
  intro z k _ _ t _ bad
  rw [excluded] at bad
  exact bad

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
