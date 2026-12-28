module

public import Proofs.BeeKEM.Security.FrontierScored
public import Proofs.BeeKEM.Security.FrontierColdTest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Phase.Private.Window
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

section

variable {m q : Nat → Nat}

def neither (u v : Spot.Test m q) : Spot.Test m q where
  run z k t :=
    let a := u.run z k t
    let b := v.run z k t
    ⟨!a.value && !b.value,a.steps + b.steps + 3⟩
  cheap := by
    obtain ⟨_,pa,a⟩ := u.cheap
    obtain ⟨_,pb,b⟩ := v.cheap
    refine ⟨_,(pa.add pb).add (PolyBound.const 3),?_⟩
    intro z k pos t len views
    exact Nat.add_le_add_right
      (Nat.add_le_add (a z k pos t len views) (b z k pos t len views)) _

def tailTest (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :=
  neither (ByRequest.Static.prices pm pq (budget q d)).test (coldTest pq)

theorem tail_scored (pm : PolyBound m) (pq : PolyBound q) (d z k : Nat) :
    EndFilter.scored ((tailTest pm pq d).run z k) k = tail m q d z k := by
  funext t
  unfold tail
  rw [← ByRequest.Static.event_eq pm pq,← cold_scored pq]
  apply propext
  simp only [EndFilter.scored,tailTest,neither,Transfer.excluded,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,Transfer.Condition.eval]
  tauto

end

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_cold_gap (ready : FlexFast T) :
    UniformSmall (magnitude (Many.flexGap hh S T (cold m q))) :=
  flex_scored pm pq room ok pr sec ready (coldTest pq) _ (cold_scored pq)

theorem flex_tail_gap (ready : FlexFast T) (d : Nat) :
    UniformSmall (magnitude (Many.flexGap hh S T (tail m q d))) :=
  flex_scored pm pq room ok pr sec ready (tailTest pm pq d) _ (tail_scored pm pq d)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_cold_gap (ready : RawFast q A) :
    UniformSmall (magnitude (Many.rawGap hh S A q (cold m q))) :=
  raw_scored pm pq room ok pr sec out ready (coldTest pq) _ (cold_scored pq)

theorem raw_tail_gap (ready : RawFast q A) (d : Nat) :
    UniformSmall (magnitude (Many.rawGap hh S A q (tail m q d))) :=
  raw_scored pm pq room ok pr sec out ready (tailTest pm pq d) _ (tail_scored pm pq d)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.FrontierBound
