module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCorrect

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

namespace Rules

variable (B : Rules m q) (pm : PolyBound m) (pq : PolyBound q)
    (d : Target.Selectors m q) (r a : Nat)

open Registration

noncomputable def correctedFlex (S : Setup P bits) (T : FlexCase P bits m q) :=
  (B.encode pm pq).flex pm pq (Folded.Threshold.poly (B.encode pm pq).poly r a) S T

noncomputable def correctedRaw (S : Setup P bits) (A : RawCase P bits m q) :=
  (B.encode pm pq).raw pm pq (Folded.Threshold.poly (B.encode pm pq).poly r a) S A

noncomputable def correctedRoot (S : Setup P bits) (A : RawCase P bits m q) :=
  (B.encode pm pq).root pm pq (Folded.Threshold.poly (B.encode pm pq).poly r a) S A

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
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ B.correctedFlex pm pq r a S T))
include secure

theorem flex_near_of (yes : RealSub q p (B.near T.d r a))
    (small : SmallOn bits (flexMass hh S T (exceptFor p))) : UniformSmall (flexKI S hh T.player) :=
  (B.encode pm pq).flex_enough pm pq _ room ok T secure
    (fun z k pos le t run h ↦ B.correct pm pq T.d r a z k pos le t run
      (yes z k pos le t run h)) small

theorem flex_near (yes : RealSub q p (B.near T.d r a)) (all : flexSupports hh S T p) :
    UniformSmall (flexKI S hh T.player) :=
  B.flex_near_of pm pq r a room ok T secure yes (small_on (flex_mass_zero hh S T all))

end

section
variable (A : RawCase P bits m q)
    (secure : WithRegistration S q reveal (fun _ : Unit ↦ B.correctedRaw pm pq r a S A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (B.correctedRoot pm pq r a S A))
include secure out

theorem raw_near_of (yes : RealSub q p (B.near A.d r a))
    (small : SmallOn bits (rawMass hh S A (exceptFor p))) : UniformSmall (rawKI S hh A.player q) :=
  (B.encode pm pq).raw_enough pm pq _ room ok A secure out
    (fun z k pos le t run h ↦ B.correct pm pq A.d r a z k pos le t run
      (yes z k pos le t run h)) small

theorem raw_near (yes : RealSub q p (B.near A.d r a)) (all : rawSupports hh S A p) :
    UniformSmall (rawKI S hh A.player q) :=
  B.raw_near_of pm pq r a room ok A secure out yes (small_on (raw_mass_zero hh S A all))

end

end Rules

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
