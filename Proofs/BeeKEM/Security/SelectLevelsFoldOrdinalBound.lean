module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Levels.Online.Adaptive.Ordinal (Guess Chart)
open TracePlan (Ordered InitialClear ExtraClear roster)

namespace Schedule

open Registration

variable (D : Schedule m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (r a : Nat)

theorem current_close : RealSub q (D.current d r a) ((D.predictor pm pq).close d r a) :=
  fun z k pos le t run yes ↦ D.active_sub pm pq d r a z k pos le t run
    (D.current_sub d r a z k pos le t run yes)

theorem exact_close : RealSub q (D.exactAt d) ((D.predictor pm pq).close d 0 0) :=
  fun z k pos le t run yes ↦ D.current_close pm pq d 0 0 z k pos le t run
    (D.exact_sub d 0 0 z k pos le t run yes)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

section
variable (T : FlexCase P bits m q)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ (D.predictor pm pq).flex pm pq r a S T))
include secure

theorem flex_active (all : flexSupports hh S T (D.active T.d r a)) :
    UniformSmall (flexKI S hh T.player) :=
  (D.predictor pm pq).flex_supported pm pq r a room ok T secure (D.active_sub pm pq T.d r a) all

theorem flex_current (all : flexSupports hh S T (D.current T.d r a)) :
    UniformSmall (flexKI S hh T.player) :=
  (D.predictor pm pq).flex_supported pm pq r a room ok T secure (D.current_close pm pq T.d r a) all

end

section
variable (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ (D.predictor pm pq).raw pm pq r a S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e ((D.predictor pm pq).root pm pq r a S A))
include secure out

theorem raw_active (all : rawSupports hh S A (D.active A.d r a)) :
    UniformSmall (rawKI S hh A.player q) :=
  (D.predictor pm pq).raw_supported pm pq r a room ok A secure out (D.active_sub pm pq A.d r a) all

theorem raw_current (all : rawSupports hh S A (D.current A.d r a)) :
    UniformSmall (rawKI S hh A.player q) :=
  (D.predictor pm pq).raw_supported pm pq r a room ok A secure out
    (D.current_close pm pq A.d r a) all

end

theorem flex_exact (T : FlexCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (D.predictor pm pq).flex pm pq 0 0 S T))
    (all : flexSupports hh S T (D.exactAt T.d)) : UniformSmall (flexKI S hh T.player) :=
  (D.predictor pm pq).flex_supported pm pq 0 0 room ok T secure (D.exact_close pm pq T.d) all

theorem raw_exact (A : RawCase P bits m q) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ (D.predictor pm pq).raw pm pq 0 0 S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e ((D.predictor pm pq).root pm pq 0 0 S A))
    (all : rawSupports hh S A (D.exactAt A.d)) : UniformSmall (rawKI S hh A.player q) :=
  (D.predictor pm pq).raw_supported pm pq 0 0 room ok A secure out (D.exact_close pm pq A.d) all

end Schedule

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
