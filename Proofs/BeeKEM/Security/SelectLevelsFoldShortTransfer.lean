module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShortBlind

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

def unseen (q : Nat → Nat) (b : ∀ z, User (m z)) : Many.Test m q := fun z _ i t ↦
  1 ≤ m z ∧ 4 ≤ q z ∧ q z ≤ 6 ∧ Accounting.blind (b z) i t

variable {i : Slot (q z)} {t : Transcript (User (m z))}

theorem needs_partner (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k i.val t) {j : Conflict.Choice m q}
    (bad : Conflict.first j z k i t) : 1 ≤ m z := by
  by_contra no
  exact no (distinct (reported run hit (local_of_duo run hit (by omega)) bad))

theorem short (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 6) (j : Conflict.Choice m q) :
    Sub (Conflict.first j) (unseen q (partner j)) := by
  obtain ⟨l,late⟩ := few
  refine ⟨l,fun z k hz pos _ i t run hit bad ↦ ?_⟩
  have ids := needs_partner run hit bad
  have small := (late z hz).resolve_left fun eq ↦ by omega
  obtain ⟨_,_,leak,_⟩ := Exposure.mem_revealed.mp bad.2.1.2
  obtain ⟨_,_,ask⟩ := hit.2.1
  have paid := Accounting.two ask leak
  obtain ⟨b,eq,blind⟩ := (Accounting.blind_iff run hit pos (by omega) _).mp bad.2.1
  have who : partner j z = b := by rw [partner,eq]; rfl
  refine ⟨ids,(Accounting.blind_size run hit blind).2.2.2,small,?_⟩
  rw [who]
  exact blind

theorem short_bound (pq : PolyBound q) (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 6) :
    PolyBound (upper m q) := by
  obtain ⟨l,late⟩ := few
  obtain ⟨a,N,le⟩ := (pq.add (PolyBound.const 1)).add (PolyBound.const (2^5))
  refine ⟨a,max l N,fun z hz ↦ le_trans ?_ (le z (max_le_iff.mp hz).2)⟩
  unfold upper
  split
  · exact Nat.le_add_right _ _
  rename_i many
  have small := (late z (max_le_iff.mp hz).1).resolve_left (fun eq ↦ many (by omega))
  have bound : CountTests.limit q z ≤ 2^5 :=
    (Nat.choose_le_two_pow (q z-1) ((q z-1)/2)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact bound.trans (Nat.le_add_left _ _)

theorem four (few : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) (b : ∀ z, User (m z)) :
    Sub (unseen q b) (never m q) := by
  obtain ⟨l,late⟩ := few
  refine ⟨l,fun z _ hz _ _ _ _ _ _ yes ↦ ?_⟩
  rcases late z hz with one|small
  · exact (Nat.ne_of_gt yes.1) one
  exact (not_lt_of_ge small) yes.2.1

end Small

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
