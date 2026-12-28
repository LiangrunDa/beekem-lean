module

public import Proofs.BeeKEM.Security.SelectLevelsGrouping

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

abbrev FlexChoice (P : Nat → Suite) (bits m q : Nat → Nat) :=
  FlexCase P bits m q → Grouping m q

abbrev RawChoice (P : Nat → Suite) (bits m q : Nat → Nat) :=
  RawCase P bits m q → Grouping m q

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexDirectory (pick : FlexChoice P bits m q) :=
  fun T ↦ flexItem hh S (pick T) T

noncomputable def rawDirectory (pick : RawChoice P bits m q) :=
  fun A ↦ rawItem hh S (pick A) A

def FlexFits (pick : FlexChoice P bits m q) : Prop :=
  ∀ T, FlexJoint hh S (pick T) T

def RawFits (pick : RawChoice P bits m q) : Prop :=
  ∀ A, RawJoint hh S (pick A) A

def RootSecurity (pick : RawChoice P bits m q) : Prop :=
  ∀ A, RandomBits.Unary.Root S.S S.T q S.e (rawExtra hh S (pick A) A)

variable {hh S} {reveal : Bool} {p : Grouping m q}
    {T : FlexCase P bits m q} {A : RawCase P bits m q}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (small : Negligible S.honestError)

include pm pq ph room ok

theorem FlexJoint.secure (joint : FlexJoint hh S p T) (tests : Checks S q (flexItem hh S p T)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_packed (G := flexTable hh S p T) (C := p.code) pm pq ph room ok p.poly p.time
    T.fast T.before ((flex_joint_iff hh S p T).mp joint) tests

theorem RawJoint.secure (joint : RawJoint hh S p A) (tests : Checks S q (rawItem hh S p A))
    (out : RandomBits.Unary.Root S.S S.T q S.e (rawExtra hh S p A)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_packed (G := rawTable hh S p A) (C := p.code) pm pq ph room ok p.poly p.time
    A.fast A.before ((raw_joint_iff hh S p A).mp joint) tests out

section Flex

variable {pick : FlexChoice P bits m q} (fit : FlexFits hh S pick)
include fit

theorem flex_paper_test (secure : Paper.Menu.Core S q reveal (flexDirectory hh S pick)) :
    Target.FlexTest hh S m q := by
  intro d σ T fast before
  let a : FlexCase P bits m q := ⟨σ,d,T,fast,before⟩
  have tests := Checks.of_core secure a
  have done := FlexJoint.secure (T := a) (p := pick a) pm pq ph room ok (fit a) tests
  exact done

include small

theorem flex_paper (secure : Paper.Menu.Core S q reveal (flexDirectory hh S pick)) :
    FlexAll hh S m q :=
  (Target.flex_all pm ok.bits pq ph (fun z ↦ (room z).le) small).mpr
    (flex_paper_test pm pq ph room ok fit secure)

theorem flex_wire {B : Paper.Wire S} (cheap : B.Fast)
    (secure : B.Secure q reveal (flexDirectory hh S pick)) : FlexAll hh S m q :=
  flex_paper pm pq ph room ok small fit (secure.core ok pq cheap)

end Flex

section Raw

variable {pick : RawChoice P bits m q} (fit : RawFits hh S pick) (extra : RootSecurity hh S pick)
include fit extra

theorem raw_paper_test (secure : Paper.Menu.Core S q reveal (rawDirectory hh S pick)) :
    Target.RawTest hh S m q := by
  intro d σ A fast before
  let a : RawCase P bits m q := ⟨σ,d,A,fast,before⟩
  have tests := Checks.of_core secure a
  have done := RawJoint.secure (A := a) (p := pick a) pm pq ph room ok (fit a) tests (extra a)
  exact done

include small

theorem raw_paper (secure : Paper.Menu.Core S q reveal (rawDirectory hh S pick)) :
    RawAll hh S m q :=
  (Target.raw_all pm ok.bits pq ph (fun z ↦ (room z).le) small).mpr
    (raw_paper_test pm pq ph room ok fit extra secure)

theorem raw_wire {B : Paper.Wire S} (cheap : B.Fast)
    (secure : B.Secure q reveal (rawDirectory hh S pick)) : RawAll hh S m q :=
  raw_paper pm pq ph room ok small fit extra (secure.core ok pq cheap)

end Raw

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
