module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMarkCell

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

def Marked (p : Flags m) (d : Target.Selectors m q) (j : Tokens m q)
    (z : Nat) (t : Transcript (User (m z))) : Prop :=
  Game.Accept 1 true t → Screen.Accept 1 (d z).2.2.1.val t ∧
    Instant.Mark (Varying.positive q z) (p z) (d z).2.2.1 t (j z)

theorem marked {R : Suite} {n l : Nat} {p : Flags m} {d : Target.Selectors m q}
    {j : Tokens m q} {z : Nat} (hl : 0 < l) (K : Keys R) (e : R.SK ↪ Bits n)
    (f : Transform (Draw R (m z) (q z) l) n)
    (B : Draw R (m z) (q z) l → Player R n (m z))
    (ord : ∀ x, Instant.Ordered (p z) (B x)) (b : Bool)
    (ω : Coins (Draw R (m z) (q z) l) (Bits n)) :
    let D := generate (m z) (q z) l hl K e
    Pinned.Ancestry.Witnessed d j z 1 (Endpoint.run D f B 1 b ω) →
      Marked p d j z (Endpoint.run D f B 1 b ω) := by
  intro D support accept
  obtain ⟨hit,cert⟩ := support accept
  have ledger := visible (p := p) (z := z) ((ord ω.1).ledger D f ω (fun _ ↦ b))
  refine ⟨hit,ledger.mark ?_ ?_ hit cert⟩
  · exact Instant.separate_of_aligned (t := Endpoint.run D f B 1 b ω)
      (Roster.aligned_derived D 1 ω (fun _ ↦ b) (B ω.1) f)
  exact Timing.actual_derived D 1 ω (fun _ ↦ b) (B ω.1) f

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

def FlexMarked (hh : ∀ z, 0 < h z) (S : Setup P bits) (a : TaggedRun P bits m q)
    (j : Tokens m q) :=
  ∀ z b ω, Marked a.flags a.C.d j z (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer a.C.player 0 z (Derived.tags x)) 1 b ω)

theorem flex_marked {a : TaggedRun P bits m q} {j : Tokens m q}
    (cert : Pinned.Ancestry.FlexWitnessed hh S (first q) j a.C) :
    FlexMarked hh S a j := by
  intro z b ω
  exact marked (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer a.C.player 0 z (Derived.tags x))
    (fun x ↦ a.ordered z 0 (Derived.tags x)) b ω (cert z b ω)

def RawMarked (hh : ∀ z, 0 < h z) (S : Setup P bits) (a : PlainRun P bits m q)
    (j : Tokens m q) :=
  ∀ z b ω, Marked a.flags a.C.d j z (Endpoint.run
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q a.C.player 0 z) 1 b ω)

theorem raw_marked {a : PlainRun P bits m q} {j : Tokens m q}
    (cert : Pinned.Ancestry.RawWitnessed hh S (first q) j a.C) :
    RawMarked hh S a j := by
  intro z b ω
  exact marked (hh z) (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q a.C.player 0 z)
    (fun _ ↦ a.ordered z 0) b ω (cert z b ω)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
