module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelayIdentify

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

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

open Accounting (thin snapshots visibleExtra blind)

def narrow (m q : Nat → Nat) : Many.Test m q :=
  fun _ _ i t ↦ thin i t (t.dag.atEvent (i.val+1))

def light (m q : Nat → Nat) : Many.Test m q :=
  fun z k i t ↦ narrow m q z k i t ∧ snapshots i t

def misses (m q : Nat → Nat) : Many.Test m q :=
  fun _ _ i t ↦ TracePlan.Unseen i t

def reports (m q : Nat → Nat) : Many.Test m q :=
  fun _ k i t ↦ ∃ b, blind b i t ∨ visibleExtra k i t b

theorem local_misses (m q : Nat → Nat) : identifies (light m q) (misses m q) := by
  intro z k pos _ i t run hit yes
  have eq := Accounting.local_full run hit pos yes.1 yes.2
  rw [CountTests.denied,and_iff_right (Native.present_of_hit run hit),eq,not_not]
  rfl

theorem local_reports (m q : Nat → Nat) : identifies (narrow m q) (reports m q) := by
  intro z k pos _ i t run hit yes
  rw [Conflict.iff_clash,and_iff_right (Native.present_of_hit run hit)]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,bad⟩ := (Accounting.local_iff run hit pos yes (Conflict.address a)).mp ha
    exact ⟨b,bad⟩
  rintro ⟨b,bad⟩
  refine ⟨finSumFinEquiv (.inl b),?_⟩
  apply (Accounting.local_iff run hit pos yes _).mpr
  exact ⟨b,by simp only [Conflict.address,Equiv.symm_apply_apply],bad⟩

theorem local_charge (pq : PolyBound q)
    (few : UniformSmall (error W (narrow m q))) :
    Describes W (reports m q) :=
  describes ((Past.localViews.few ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes⟩).cost pq)
    (local_reports m q) few

theorem light_charge (pq : PolyBound q)
    (few : UniformSmall (error W (light m q))) :
    Describes W (misses m q) :=
  describes ((Past.localViews.few ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1⟩).cost pq)
    (local_misses m q) few

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
