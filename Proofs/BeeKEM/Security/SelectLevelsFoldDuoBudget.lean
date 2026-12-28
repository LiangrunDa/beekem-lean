module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)
open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def seats (q : Nat → Nat) (r : Nat) (z : Nat) := (q z+1)^r

theorem seats_poly (pq : PolyBound q) (r : Nat) : PolyBound (seats q r) :=
  pow_poly (pq.add (PolyBound.const 1)) r

theorem linear_poly (pq : PolyBound q) : PolyBound (fun z ↦ q z+1) :=
  pq.add (PolyBound.const 1)

variable (d : Target.Selectors m q)

def boundedCandidates (r : Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → TracePlan.InitialClear k i t ∧ TracePlan.CandidatesClear k i t ∧
    (TracePlan.members i t).card + (TracePlan.candidates i t).card ≤ r+1

def boundedPeers (r : Nat) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → TracePlan.InitialClear k i t ∧ TracePlan.LocalPeers i t ∧
    (TracePlan.members i t).card ≤ r+1

def paired : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → TracePlan.InitialClear k i t ∧ (TracePlan.people i t).card ≤ 2

def pairHit : PublicEvent m := fun z k ↦ Reentry.PairHit k (d z).2.2.1

theorem candidates_sub (r : Nat) :
    RealSub q (boundedCandidates d r) (safe d (seats q r)) := by
  intro z k _ _ t run good hit
  obtain ⟨ok,clear,few⟩ := good hit
  exact (Cuts.candidates_light run hit clear few).mpr ok

theorem peers_sub (r : Nat) : RealSub q (boundedPeers d r) (safe d (seats q r)) := by
  intro z k _ _ t run good hit
  obtain ⟨ok,vis,few⟩ := good hit
  exact (Cuts.local_light run hit vis few).mpr ok

theorem paired_sub : RealSub q (paired d) (safe d (fun z ↦ q z+1)) := by
  intro z k _ _ t run good hit
  obtain ⟨ok,few⟩ := good hit
  obtain ⟨full,fee⟩ := (Cuts.pair_light run hit few).mpr ok
  exact ⟨full,fee.trans (show max 1 (q z-1) ≤ q z+1 by omega)⟩

theorem duo_exact (few : ∀ z, m z ≤ 1) :
    RealIff q (rest d (fun z ↦ q z+1)) (initialHit d) := by
  intro z k _ _ t run
  exact and_congr_right fun hit ↦ not_congr (Cuts.duo_light run (few z) hit)

theorem duo_pair (few : ∀ z, m z ≤ 1) :
    RealIff q (rest d (fun z ↦ q z+1)) (pairHit d) := by
  intro z k pos le t run
  exact (duo_exact d few z k pos le t run).trans (run.duo_hit (few z))

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
