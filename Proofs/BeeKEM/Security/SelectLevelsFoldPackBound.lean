module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackTogether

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

open Adaptive.Greedy (Repeats)
open Adaptive.Ordinal (seed loss costAt)

namespace Pack

open Registration

variable {p : PublicEvent m} {r a : Nat}
    (pl : PolyBound L) (pm : PolyBound m) (pq : PolyBound q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

section
variable (T : FlexCase P bits m q) (H : Pack T.d p L r a)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ ((H.plans pl).rules pm pq).correctedFlex pm pq r a S T))
include secure

theorem flex_enough (small : SmallOn bits (flexMass hh S T (exceptFor p))) :
    UniformSmall (flexKI S hh T.player) :=
  ((H.plans pl).rules pm pq).flex_near_of pm pq r a room ok T secure (H.near pl pm pq) small

theorem flex (all : flexSupports hh S T p) : UniformSmall (flexKI S hh T.player) :=
  ((H.plans pl).rules pm pq).flex_near pm pq r a room ok T secure (H.near pl pm pq) all

end

section
variable (A : RawCase P bits m q) (H : Pack A.d p L r a)
    (secure : WithRegistration S q reveal
      (fun _ : Unit ↦ ((H.plans pl).rules pm pq).correctedRaw pm pq r a S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (((H.plans pl).rules pm pq).correctedRoot pm pq r a S A))
include secure out

theorem raw_enough (small : SmallOn bits (rawMass hh S A (exceptFor p))) :
    UniformSmall (rawKI S hh A.player q) :=
  ((H.plans pl).rules pm pq).raw_near_of pm pq r a room ok A secure out (H.near pl pm pq) small

theorem raw (all : rawSupports hh S A p) : UniformSmall (rawKI S hh A.player q) :=
  ((H.plans pl).rules pm pq).raw_near pm pq r a room ok A secure out (H.near pl pm pq) all

end

end Pack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
