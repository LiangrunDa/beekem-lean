module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionPair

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
open Wide.Select.Meter (first first_value first_steps)
open Survives (Property)
open Survives.Focus (atSlot)

variable {E : Condition m q} {u v : Many.Test m q} {i : Slot (q z)} {t : Transcript (User (m z))}

def meet (u v : Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ u z k i t ∧ v z k i t

def Reports (D : Condition m q) (u : Many.Test m q) :=
  ∀ z k (i : Slot (q z)) t, ¬ (D.rule z k).holds (atSlot i t) ↔
    Screen.Marked i.val t ∧ u z k i t

theorem Reports.stays (report : Reports D u) (hit : Screen.Marked i.val t) :
    u z k i (atSlot i t) ↔ u z k i t := by
  have eq := report z k i (atSlot i t)
  rw [Survives.Focus.iter,report,Survives.Focus.marked,and_iff_right hit,and_iff_right
    (show i.val = i.val ∧ Screen.Marked i.val t from ⟨rfl,hit⟩)] at eq
  exact eq.symm

theorem together_iff (pq : PolyBound q) (left : Reports D u) (right : Reports E v)
    (z k : Nat) (t : Transcript (User (m z))) :
    ¬ ((together pq D E).rule z k).holds t ↔
      ∃ i : Slot (q z), Screen.Marked i.val t ∧ meet u v z k i t := by
  change ¬ (pair D E).All z k t ↔ _
  simp only [Options.All,not_forall,not_exists]
  refine exists_congr fun i ↦ ?_
  constructor
  · intro no
    have l := (left z k i t).mp (no (0 : Fin 2))
    exact ⟨l.1,l.2,((right z k i t).mp (no (1 : Fin 2))).2⟩
  rintro ⟨hit,a,b⟩ x
  change Fin 2 at x
  fin_cases x
  · exact (left z k i t).mpr ⟨hit,a⟩
  exact (right z k i t).mpr ⟨hit,b⟩

theorem Reports.meet (pq : PolyBound q) (left : Reports D u) (right : Reports E v) :
    Reports (together pq D E) (Transfer.meet u v) := by
  intro z k i t
  rw [together_iff pq left right]
  constructor
  · rintro ⟨j,mark,a,b⟩
    obtain ⟨eq,yes⟩ := Survives.Focus.marked.mp mark
    obtain rfl : j = i := Fin.ext eq
    exact ⟨yes,(left.stays yes).mp a,(right.stays yes).mp b⟩
  rintro ⟨hit,a,b⟩
  exact ⟨i,Survives.Focus.marked.mpr ⟨rfl,hit⟩,(left.stays hit).mpr a,(right.stays hit).mpr b⟩

theorem combined (pq : PolyBound q) (left : Reports D u) (right : Reports E v) :
    excluded (together pq D E) = Many.someSlot (meet u v) := by
  funext z k t
  apply propext
  rw [excluded,together_iff pq left right]
  exact ⟨fun ⟨ok,i,mark,no⟩ ↦ ⟨i,⟨ok,mark⟩,no⟩,fun ⟨i,⟨ok,mark⟩,no⟩ ↦ ⟨ok,i,mark,no⟩⟩

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
