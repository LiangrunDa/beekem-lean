module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLedgerRequest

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

namespace Coverage

open ByRequest (uncovered uncovered_iff)
open Survives.Position (slice)
open Phase (windowEntry_hit)

def Serves (B : Policies.Rules m q) (u : Many.Test m q) :=
  ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 → ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
    Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t →
    u z k i t → Cuts.Full (Varying.positive q z) k i t →
    ∀ p : Slot (q z), Screen.Marked i.val (record p.val t) →
      ∃ a, Covers ((B.entry z k a).atLog (record p.val t)) (Varying.positive q z) k i t

def Approximation (W : Law m) (q : Nat → Nat) :=
  ∀ a : Nat, ∃ B : Policies.Rules m q, ∃ u : Many.Test m q,
    Serves B u ∧ Accuracy a (error W (outside u))

def misses (B : Policies.Rules m q) := mismatch (Many.someSlot (uncovered B)) (conflict m q)

variable {B : Policies.Rules m q}

theorem Serves.less (good : Serves B u) :
    RealSub q (misses B) (Many.someSlot (notAt (outside u))) := by
  rintro z k pos cap t run (⟨⟨i,hit,bad⟩,no⟩|⟨bad,no⟩)
  · obtain ⟨p,mark,_,none⟩ := (uncovered_iff B i t).mp bad
    exact ⟨i,hit,fun has ↦ none
      (good pos cap run hit (has.resolve_left no) (fits_here run hit no) p mark)⟩
  exact (no (conflict_missed B z k pos cap t run bad)).elim

theorem covers_kept (B : Policies.Rules m q) : Serves B (notAt (uncovered B)) := by
  intro z k pos cap i t run hit keep _ p mark
  exact of_not_not fun no ↦ keep ((uncovered_iff B i t).mpr
    ⟨p,mark,Native.present_of_hit run hit,no⟩)

theorem misses_of_not_kept (B : Policies.Rules m q) :
    RealSub q (Many.someSlot (notAt (outside (notAt (uncovered B))))) (misses B) := by
  rintro z k _ _ t _ ⟨i,hit,no⟩
  exact .inl ⟨⟨i,hit,of_not_not (fun miss ↦ no (.inr miss))⟩,fun bad ↦ no (.inl bad)⟩

theorem approx_iff (real : Actual W q) :
    Approximation W q ↔ ∀ a : Nat, ∃ B : Policies.Rules m q, Accuracy a (mass q W (misses B)) := by
  constructor
  · intro approx a
    obtain ⟨B,u,good,small⟩ := approx a
    exact ⟨B,small.mono fun z k pos ↦ real good.less (clipped_pos q z pos) (clipped_le q z k)⟩
  intro all a
  obtain ⟨B,small⟩ := all a
  exact ⟨B,_,covers_kept B,small.mono fun z k pos ↦ real (misses_of_not_kept B)
    (clipped_pos q z pos) (clipped_le q z k)⟩

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
