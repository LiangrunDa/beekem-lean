module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchPair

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

namespace Matching

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

def Paired (p : Flags m) (d : Target.Selectors m q)
    (z : Nat) (t : Transcript (User (m z))) : Prop :=
  Game.Accept 1 true t → Storage.Pair (p z) (d z).2.2.1 t

theorem paired {U : Suite} {n l : Nat} {p : Flags m} {d : Target.Selectors m q}
    {j : Tokens m q} {z : Nat} (few : m z ≤ 1) (ok : Fixed p)
    (D : Data (User (m z)) (Draw U (m z) (q z) l) U n)
    (f : Transform (Draw U (m z) (q z) l) n)
    (B : Draw U (m z) (q z) l → Player U n (m z))
    (lim : ∀ x, Game.QueryBound (B x) (q z+1))
    (ord : ∀ x, Instant.Ordered (p z) (B x)) (b : Bool)
    (ω : Coins (Draw U (m z) (q z) l) (Bits n))
    (report : Marked p d j z (Endpoint.run D f B 1 b ω)) :
    Paired p d z (Endpoint.run D f B 1 b ω) := by
  intro good
  have run := Replay.Script.endpoint (Varying.positive q z) (Family.space q z) D f B lim 1 b ω
  have ledger := visible (p := p) (z := z) ((ord ω.1).ledger D f ω (fun _ ↦ b))
  obtain ⟨hit,mark⟩ := report good
  exact (Storage.match_pair few run (ok z) ledger hit mark).2.2

def FlexPair (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (c : Restricted.TaggedSet P bits m q Fixed) :=
  ∀ z b ω, Paired c.val.flags c.val.C.d z (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer c.val.C.player 0 z (Derived.tags x)) 1 b ω)

theorem flex_pair (few : ∀ z, m z ≤ 1) {c : Restricted.TaggedSet P bits m q Fixed} {j : Tokens m q}
    (cert : FlexMarked hh S c.val j) : FlexPair hh S c := by
  intro z b ω
  exact paired (few z) c.property
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer c.val.C.player 0 z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix c.val.C.player 0) z (Derived.tags x))
    (fun x ↦ c.val.ordered z 0 (Derived.tags x)) b ω (cert z b ω)

def RawPair (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (c : Restricted.PlainSet P bits m q Fixed) :=
  ∀ z b ω, Paired c.val.flags c.val.C.d z (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q c.val.C.player 0 z) 1 b ω)

theorem raw_pair (few : ∀ z, m z ≤ 1) {c : Restricted.PlainSet P bits m q Fixed} {j : Tokens m q}
    (cert : RawMarked hh S c.val j) : RawPair hh S c := by
  intro z b ω
  exact paired (few z) c.property
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q c.val.C.player 0 z)
    (fun _ ↦ Actor.originals_limit q (fix c.val.C.player 0) z)
    (fun _ ↦ c.val.ordered z 0) b ω (cert z b ω)

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
