module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityGroups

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

namespace Primary

open Instant.Priority (Key First slots inspect)
open Pinned.Ancestry (audit)
open Cutoff (vote)
variable {z : Nat} {d : Target.Selectors m q} {p : Flags m}

def evidence (p : Flags m) (d : Target.Selectors m q) (j : Addresses m q) : PublicEvent m :=
  fun z k t ↦ Cutoff.scored d z k t ∧
    TracePlan.Feasible (height q z) (d z).2.2.1 t ∧
    First (Varying.positive q z) (p z) (d z).2.2.1 t (j z)

def Supports (p : Flags m) (d : Target.Selectors m q) (j : Addresses m q)
    (z : Nat) (t : Transcript (User (m z))) : Prop :=
  Game.Accept 1 true t → evidence p d j z 1 t

variable (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (j : Pinned.Choice (groups pm pq d))

theorem stamp_first {t : Transcript (User (m z))}
    (ledger : Instant.Ledger (p z) (Reserve.ids (m z)) t)
    (sep : Instant.Separate t) (log : Timing.EntryLog t.dag t.log)
    (len : t.log.length ≤ q z+1) (good : event (stamp pm pq d j) z 1 t) :
    evidence p d (decode pm pq d j) z 1 t := by
  rw [stamp,Pinned.event_cell] at good
  obtain ⟨good,eq⟩ := good
  obtain ⟨hit,yes⟩ := Instant.Priority.inspect_first (Varying.positive q z) ledger sep log len good
  have ready := (AncestorCheck.report (Varying.positive q z) Nat.zero_lt_one log len good).2.1
  refine ⟨hit,ready,?_⟩
  rw [decode,← eq]
  exact yes.parse_code.symm ▸ yes

theorem endpoint {R : Suite} {n : Nat} {Ω : Type} (p : Flags m) (z : Nat)
    (D : Data (User (m z)) Ω R n) (f : Transform Ω n)
    (B : Ω → Player R n (m z)) (lim : ∀ x, Game.QueryBound (B x) (q z+1))
    (ord : ∀ x, Instant.Ordered (p z) (B x))
    (stay : ∀ x, EndFilter.wrap ((stamp pm pq d j).run z 1) (B x) = B x)
    (b : Bool) (ω : Coins Ω (Bits n)) :
    Supports p d (decode pm pq d j) z (Endpoint.run D f B 1 b ω) := by
  intro accept
  let F := (stamp pm pq d j).run z 1
  have eq := EndFilter.run_filter D f B F 1 b ω
  rw [show (fun x ↦ EndFilter.wrap F (B x)) = B from funext stay] at eq
  have yes := congrArg Transcript.guess eq
  have ledger := visible (p := p) (z := z) ((ord ω.1).ledger D f ω (fun _ ↦ b))
  exact stamp_first pm pq d j ledger
    (Instant.separate_of_aligned (t := Endpoint.run D f B 1 b ω)
      (Roster.aligned_derived D 1 ω (fun _ ↦ b) (B ω.1) f))
    (Timing.entries_derived D 1 ω (fun _ ↦ b) (B ω.1) f)
    ((lim ω.1).length (D.derived f).game 1 (fun _ ↦ b) ω)
    ⟨accept,(EndFilter.kept F _ (yes.symm.trans accept.2)).2⟩

end Primary

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
