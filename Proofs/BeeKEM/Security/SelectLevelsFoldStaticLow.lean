module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStaticTarget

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

open Attention (Law)

def fullCheck (pm : PolyBound m) (pq : PolyBound q) :=
  prices pm pq (CountTests.limit q)

def Low (W : Law m) (w : Schedule q) :=
  ∀ a, ∃ L : Nat → Nat, PolyBound L ∧
    Accuracy a (fun z _ ↦ (W z (w.win z)).value
      (Many.someSlot (CountTests.expensive m q L) z (w.win z)))

variable (pm : PolyBound m) (pq : PolyBound q)

theorem full_eq :
    Transfer.excluded (fullCheck pm pq) = Many.someSlot (CountTests.denied m q) := by
  rw [fullCheck,event_eq,CountTests.short_eq]

theorem full_inc : Transfer.Includes (fullCheck pm pq) (CountTests.denied m q) := by
  intro z k _ _ t _ no
  rw [full_eq] at no
  exact no

theorem Low.approximate {W : Law m} {w : Schedule q}
    (low : Low W w) (clear : ∀ z, (W z (w.win z)).value
      (Transfer.excluded (fullCheck pm pq) z (w.win z)) = 0) (a : Nat) :
    ∃ L : Nat → Nat, PolyBound L ∧ Transfer.OnSchedule W w (prices pm pq L) a := by
  obtain ⟨L,pL,few⟩ := low a
  refine ⟨L,pL,few.mono fun z _ _ ↦ ?_⟩
  rw [event_eq]
  have no := clear z
  rw [full_eq] at no
  let j := w.win z
  have le := (W z j).union_le (Many.someSlot (CountTests.denied m q) z j)
    (Many.someSlot (CountTests.expensive m q L) z j)
  rw [no,zero_add] at le
  refine ((W z j).mono ?_).trans le
  rintro t ⟨i,hit,bad|high⟩
  · exact .inl ⟨i,hit,bad⟩
  exact .inr ⟨i,hit,high⟩

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
