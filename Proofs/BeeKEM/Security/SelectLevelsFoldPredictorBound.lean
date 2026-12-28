module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPredictor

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

namespace Predictor

variable (Y : Predictor m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (r a : Nat)

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {p : PublicEvent m}
include room ok

section
variable (T : FlexCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ Y.flex pm pq r a S T))
include secure

theorem flex_supported (yes : RealSub q p (Y.close T.d r a)) (all : flexSupports hh S T p) :
    UniformSmall (flexKI S hh T.player) :=
  (Y.features pm pq).flex_supported pm pq _ room ok T secure
    (fun z k pos le t run hit ↦ Y.correct pm pq T.d r a z k pos le t run
      (yes z k pos le t run hit)) all

theorem flex_close (all : flexSupports hh S T (Y.close T.d r a)) :
    UniformSmall (flexKI S hh T.player) :=
  Y.flex_supported pm pq r a room ok T secure (fun _ _ _ _ _ _ ↦ id) all

end

section
variable (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ Y.raw pm pq r a S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (Y.root pm pq r a S A))
include secure out

theorem raw_supported (yes : RealSub q p (Y.close A.d r a)) (all : rawSupports hh S A p) :
    UniformSmall (rawKI S hh A.player q) :=
  (Y.features pm pq).raw_supported pm pq _ room ok A secure out
    (fun z k pos le t run hit ↦ Y.correct pm pq A.d r a z k pos le t run
      (yes z k pos le t run hit)) all

theorem raw_close (all : rawSupports hh S A (Y.close A.d r a)) :
    UniformSmall (rawKI S hh A.player q) :=
  Y.raw_supported pm pq r a room ok A secure out (fun _ _ _ _ _ _ ↦ id) all

end

end Predictor

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
