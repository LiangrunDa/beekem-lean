module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsReject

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

open Cutoff (FlexGuess RawGuess Enforces scored)
variable (pm : PolyBound m) (pq : PolyBound q) (D : Library m q)

def screen (d : Target.Selectors m q) : Spot.Test m q :=
  ⟨fun z k ↦ OperationTrace.reject (D.entry z) (height (expanded m q) z) k (d z).2.2.1,_,
    (OperationTrace.test_poly_fee pm pq (poly_height (Forecast.poly pm pq)) D.poly).add
      (PolyBound.const 1),fun z k _ t len views ↦
        OperationTrace.reject_steps (D.entry z) _ k (d z).2.2.1 t len views⟩

theorem enforces (d : Target.Selectors m q) : Enforces d (missed D d) (screen pm pq D d) :=
  ⟨fun z k t _ ↦ OperationTrace.reject_iff (D.entry z) _ k (d z).2.2.1 t,
    fun _ _ _ _ hit ↦ hit.1⟩

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

def flex_case (s : Schedule q) (C : FlexCase P bits m q) : FlexCase P bits m q :=
  Pinned.selectFlex pq s (screen pm pq D C.d) C

theorem flex_guess (s : Schedule q) (C : FlexCase P bits m q) :
    FlexGuess hh S s (flex_case pm pq D s C) (missed D C.d) :=
  Cutoff.flex_guess pq s C (enforces pm pq D C.d)

theorem flex_scored {D : Library m q} {C : FlexCase P bits m q}
    (yes : FlexGuess hh S s C (missed D C.d)) : FlexGuess hh S s C (scored C.d) :=
  fun z b ω good ↦ (yes z b ω good).1

def raw_case (s : Schedule q) (C : RawCase P bits m q) : RawCase P bits m q :=
  Pinned.selectRaw pq s (screen pm pq D C.d) C

theorem raw_guess (s : Schedule q) (C : RawCase P bits m q) :
    RawGuess hh S s (raw_case pm pq D s C) (missed D C.d) :=
  Cutoff.raw_guess pq s C (enforces pm pq D C.d)

theorem raw_scored {D : Library m q} {C : RawCase P bits m q}
    (yes : RawGuess hh S s C (missed D C.d)) : RawGuess hh S s C (scored C.d) :=
  fun z b ω good ↦ (yes z b ω good).1

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
