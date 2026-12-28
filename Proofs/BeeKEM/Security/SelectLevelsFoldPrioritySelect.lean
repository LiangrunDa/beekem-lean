module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityEndpoint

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

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}
    (pm : PolyBound m) (pq : PolyBound q)

def FlexSupports (hh : ∀ z, 0 < h z) (S : Setup P bits) (a : TaggedRun P bits m q)
    (j : Addresses m q) :=
  ∀ z b ω, Supports a.flags a.C.d j z (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer a.C.player 0 z (Derived.tags x)) 1 b ω)

theorem flex_select (a : TaggedRun P bits m q) (j : Pinned.Choice (groups pm pq a.C.d)) :
    FlexSupports hh S (a.restrict pq (stamp pm pq a.C.d j)) (decode pm pq a.C.d j) := by
  let u := stamp pm pq a.C.d j
  let c := a.restrict pq u
  intro z b ω
  have yes := Pinned.flex_same pq (first q) u a.C
  exact endpoint pm pq a.C.d j a.flags z
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer c.C.player 0 z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix c.C.player 0) z (Derived.tags x))
    (fun x ↦ c.ordered z 0 (Derived.tags x)) (fun x ↦ yes z 0 (Derived.tags x)) b ω

def RawSupports (hh : ∀ z, 0 < h z) (S : Setup P bits) (a : PlainRun P bits m q)
    (j : Addresses m q) :=
  ∀ z b ω, Supports a.flags a.C.d j z (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q a.C.player 0 z) 1 b ω)

theorem raw_select (a : PlainRun P bits m q) (j : Pinned.Choice (groups pm pq a.C.d)) :
    RawSupports hh S (a.restrict pq (stamp pm pq a.C.d j)) (decode pm pq a.C.d j) := by
  let u := stamp pm pq a.C.d j
  let c := a.restrict pq u
  intro z b ω
  have yes := Pinned.raw_same pq (first q) u a.C
  exact endpoint pm pq a.C.d j a.flags z
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q c.C.player 0 z)
    (fun _ ↦ Actor.originals_limit q (fix c.C.player 0) z)
    (fun _ ↦ c.ordered z 0) (fun _ ↦ yes z 0) b ω

end Primary

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
