module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawCut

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

namespace Forcing

open Limit (Demands)
open Replay (RealLog)
open Attention (Law)

variable {p v : Demands m q} {t : Transcript (User (m z))}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (C : ByTables p)

def FlexPrecision (p : Demands m q) (hh : ∀ z, 0 < h z) (S : Setup P bits) : Prop :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b ≥ a,
    ∀ T : FlexCase P bits m q, T.d = d → FlexHard hh S s b T → FlexGuess hh S s T (p d b) →
      Precise s a (magnitude (flexEvent hh S T (vote m)))

include pm pq room C in
theorem flex_iff (one : Immediate.FlexCheck S m (expanded m q)) :
    Target.FlexTest hh S m q ↔ FlexPrecision p hh S := by
  constructor
  · intro all d s a
    refine ⟨a,le_rfl,?_⟩
    intro T _ hard _
    obtain ⟨l,low⟩ := (all T.d T.player T.fast T.before).schedule s.win s.pos a
    exact ⟨l,fun z hz ↦ by rw [←hard.vote_eq]; exact low z hz⟩
  intro yes d σ player fast before
  let T : FlexCase P bits m q := ⟨σ,d,player,fast,before⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  refine Pinned.approximate (flex_close pm pq room C one T) ?_
  intro s a
  obtain ⟨b,_,test⟩ := yes T.d s a
  obtain ⟨X,eq,hard,extra,rate⟩ := flex_cut (hh := hh) (S := S) pm pq C s T b
  obtain ⟨l,low⟩ := test X eq hard (eq ▸ extra)
  refine ⟨b,l,?_⟩
  intro z hz
  rw [← rate,hard.vote_eq]
  exact low z hz

def RawPrecision (p : Demands m q) (hh : ∀ z, 0 < h z) (S : Setup P bits) : Prop :=
  ∀ (d : Target.Selectors m q) (s : Schedule q) (a : Nat), ∃ b ≥ a,
    ∀ A : RawCase P bits m q, A.d = d → RawHard hh S s b A → RawGuess hh S s A (p d b) →
      Precise s a (magnitude (rawEvent hh S A (vote m)))

include pm pq room C in
theorem raw_iff (one : Immediate.RawCheck S m (expanded m q)) :
    Target.RawTest hh S m q ↔ RawPrecision p hh S := by
  constructor
  · intro all d s a
    refine ⟨a,le_rfl,?_⟩
    intro A _ hard _
    obtain ⟨l,low⟩ := (all A.d A.player A.fast A.before).schedule s.win s.pos a
    exact ⟨l,fun z hz ↦ by rw [←hard.vote_eq]; exact low z hz⟩
  intro yes d σ player fast before
  let A : RawCase P bits m q := ⟨σ,d,player,fast,before⟩
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  refine Pinned.approximate (raw_close pm pq room C one A) ?_
  intro s a
  obtain ⟨b,_,test⟩ := yes A.d s a
  obtain ⟨X,eq,hard,extra,rate⟩ := raw_cut (hh := hh) (S := S) pm pq C s A b
  obtain ⟨l,low⟩ := test X eq hard (eq ▸ extra)
  refine ⟨b,l,?_⟩
  intro z hz
  rw [← rate,hard.vote_eq]
  exact low z hz

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
