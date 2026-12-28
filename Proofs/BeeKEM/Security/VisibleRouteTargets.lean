module

public import Proofs.BeeKEM.Security.VisibleRouteSecurity
public import Proofs.BeeKEM.Security.SelectLevelsFoldFixedPolicyPass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.ByRequest

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Phase.Private.Window
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
    (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok

namespace Static

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_fixed_test : Target.FlexTest hh S m q := by
  intro d σ T ready _
  exact flex_ki pm pq room ok sec (PolyBound.const 0) ready

theorem flex_every (u : Many.Test m q) : Transfer.FlexTarget hh S u :=
  Transfer.flex_necessary (flex_fixed_test pm pq room ok sec)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_fixed_test : Target.RawTest hh S m q := by
  intro d σ A ready _
  exact raw_ki pm pq room ok sec out (PolyBound.const 0) ready

theorem raw_every (u : Many.Test m q) : Transfer.RawTarget hh S u :=
  Transfer.raw_necessary (raw_fixed_test pm pq room ok sec out)

end

end Static

namespace FixedPolicy

include ph small

section
variable (sec : WithRegistration S q reveal (FixedPolicy.flex pm pq S))
include sec

theorem flex_security : FlexAll hh S m q := by
  intro r pr σ T ready
  exact Static.flex_security pm pq room ok ph small (flex_static pm pq sec) pr T ready

end

section
variable (sec : WithRegistration S q reveal (FixedPolicy.raw pm pq S))
    (out : ∀ J : FixedPolicy.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (FixedPolicy.root pm pq S J))
include sec out

theorem raw_security : RawAll hh S m q := by
  intro r pr σ A ready
  exact Static.raw_security pm pq room ok ph small (raw_static pm pq sec)
    (fun J ↦ out (fromRaw pm pq J)) pr A ready

end

end FixedPolicy

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.ByRequest
