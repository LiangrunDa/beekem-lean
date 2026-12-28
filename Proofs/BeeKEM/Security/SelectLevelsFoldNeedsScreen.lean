module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsFamily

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

open OperationTrace (Locked Heavy errors flip middle)
open Cutoff (FlexGuess RawGuess Enforces scored)
open FinalTests (both negate)

variable {t : Transcript (User (m z))} {D : Library m q}

variable (pm : PolyBound m) (pq : PolyBound q)

def detector (d : Target.Selectors m q) : Spot.Test m q :=
  ⟨fun z k ↦ OperationTrace.detect (height (expanded m q) z) k (d z).2.2.1,
    _,OperationTrace.detect_poly pm pq (poly_height (Forecast.poly pm pq)),
    fun z k _ _ len views ↦ OperationTrace.detect_steps _ k (d z).2.2.1 len views⟩

theorem detects (d : Target.Selectors m q) (z k t) :
    ((detector pm pq d).run z k t).value = true ↔ locked d z k t :=
  OperationTrace.detect_iff _ _ _ _

def stuck (d : Target.Selectors m q) : Spot.Test m q :=
  both (Cutoff.screen (Cutoff.blank m q) d pm pq) (detector pm pq d)

def gap (D : Library m q) (d : Target.Selectors m q) : Spot.Test m q :=
  both (screen pm pq D d) (negate (detector pm pq d))

theorem forces (d : Target.Selectors m q) : Enforces d (forced d) (stuck pm pq d) := by
  refine ⟨fun z k t log ↦ ?_,fun _ _ _ _ yes ↦ yes.1⟩
  simp only [stuck,both,Cost.Tick.both_true,← and_assoc,
    (Cutoff.keep pm pq d).guesses z k t log,detects,forced]

theorem spares (D : Library m q) (d : Target.Selectors m q) :
    Enforces d (spare D d) (gap pm pq D d) := by
  refine ⟨fun z k t log ↦ ?_,fun _ _ _ _ yes ↦ yes.1.1⟩
  simp only [gap,both,Cost.Tick.both_true,negate,Cost.Tick.map,Bool.not_eq_true',
    ← Bool.not_eq_true,← and_assoc,(enforces pm pq D d).guesses z k t log,detects,spare]

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
