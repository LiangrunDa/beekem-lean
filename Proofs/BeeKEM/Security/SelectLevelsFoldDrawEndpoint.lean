module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawResidual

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

variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (C : ByTables p)
    (W : Law m) (pq : PolyBound q) (s : Schedule q) (b : Nat)

theorem flex_forced (T : FlexCase P bits m q)
    (ok : FlexGuess hh S s T (residual C W T.d pq b)) :
    FlexGuess hh S s T (far T.d b) ∧ FlexGuess hh S s T (p T.d b) := by
  have both : FlexGuess hh S s T (fun z k t ↦ far T.d b z k t ∧ p T.d b z k t) := by
    intro z bit ω t yes
    refine forced C W T.d pq b (s.cap z) ?_ (ok z bit ω yes)
    exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer T.player 0 z (Derived.tags x))
      (fun x ↦ Actor.tagged_limit (fix T.player 0) z (Derived.tags x)) (s.win z) bit ω
  exact ⟨fun z bit ω h ↦ (both z bit ω h).1,fun z bit ω h ↦ (both z bit ω h).2⟩

theorem raw_forced (A : RawCase P bits m q)
    (ok : RawGuess hh S s A (residual C W A.d pq b)) :
    RawGuess hh S s A (far A.d b) ∧ RawGuess hh S s A (p A.d b) := by
  have both : RawGuess hh S s A (fun z k t ↦ far A.d b z k t ∧ p A.d b z k t) := by
    intro z bit ω t yes
    refine forced C W A.d pq b (s.cap z) ?_ (ok z bit ω yes)
    exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q A.player 0 z)
      (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (s.win z) bit ω
  exact ⟨fun z bit ω h ↦ (both z bit ω h).1,fun z bit ω h ↦ (both z bit ω h).2⟩

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
