module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOutputReal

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

namespace Small

open Finset
open TracePlan (chosen required roster members LocalPeers)
open Transfer.Output (Sub never)
open Shape (witness High Curve)

def localPair {m q : Nat} (i : Slot q) (t : Transcript (User m)) :=
  LocalPeers i t ∧ (members i t).card ≤ 2

def partner (j : Conflict.Choice m q) (z : Nat) : User (m z) :=
  Sum.elim id (fun _ ↦ 0) (Conflict.address (j z))

def pair (q : Nat → Nat) (b : ∀ z, User (m z)) : Many.Test m q := fun z k i t ↦
  roster i t = {.inl (b z), .inr i} ∧
    ∃ s, Query.compromise (b z) s ∈ t.log ∧
      Scan.later t.log s (b z) (Scan.lastAdd t.log s (b z)) < k

variable {i : Slot (q z)} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t)
include run hit

theorem local_of_people (few : (TracePlan.people i t).card ≤ 2) :
    localPair i t :=
  ⟨(run.sees_pair hit.2.2 few).localPeers,(card_le_card (run.members_people hit.2.2)).trans few⟩

theorem local_of_duo (few : m z ≤ 1) : localPair i t :=
  ⟨(run.duo_sees few hit.2.2).localPeers,(TracePlan.members_le ..).trans (Nat.succ_le_succ few)⟩

theorem bill (small : localPair i t)
    (full : Cuts.Full (Varying.positive q z) k i t) :
    Cuts.price (Varying.positive q z) k i t ≤ q z + 1 := by
  have count := (Cuts.roster_coords (run.local_roster hit.2.2 small.1)).trans small.2
  exact (Cuts.price_single run hit full (Nat.le_of_succ_le_succ count)).trans (by omega)

theorem reported {j : Conflict.Choice m q} (small : localPair i t)
    (bad : Conflict.first j z k i t) : pair q (partner j) z k i t := by
  have no : CountTests.denied m q z k i t := Conflict.iff_clash.mpr ⟨bad.1,_,bad.2.1⟩
  have fail : Reentry.InitialHit k i t :=
    ⟨hit,fun ok ↦ no.2 ((run.local_full hit small.1).mpr ok)⟩
  obtain ⟨_,b,eq,leak⟩ := (run.pair_hit small.1 small.2).mp fail
  have on := bad.2.1.1
  rw [run.local_roster hit.2.2 small.1,eq,mem_insert,mem_singleton] at on
  have addr : Conflict.address (j z) = .inl b := by
    refine on.resolve_right fun same ↦ ?_
    have held := bad.2.1.2
    rw [same,Exposure.revealed_iff,Cuts.target_permitted run hit] at held
    contradiction
  have who : partner j z = b := by rw [partner,addr]; rfl
  rw [pair,who]
  exact ⟨eq,leak⟩

omit run hit in
theorem distinct {b : ∀ z, User (m z)} (yes : pair q b z k i t) : 1 ≤ m z := by
  have two : (roster i t).card = 2 := by rw [yes.1]; simp
  have le := (card_image_le (f := TracePlan.address i t) (s := members i t)).trans
    (TracePlan.members_le ..)
  exact Nat.le_of_succ_le_succ (two.symm.trans_le le)

end Small

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
