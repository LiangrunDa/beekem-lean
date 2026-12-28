module

public import Proofs.BeeKEM.Security.PhasePrivatePairs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open Learning Learning.BatchFit Learning.BatchFit.Prune Learning.BatchFit.Prune.Meter
open Wide Wide.Select
open Lottery (Short)
open Joint.Meter (PairCode)
open BatchFit.Meter (Codes)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)

variable {bits m q h N B W w t : Nat → Nat} {C : BatchFit.Plans bits m q N B W}
    {Y : Nat → Joint.Records bits m q N w}

variable (P : Nat → Suite) (h : Nat → Nat) (U : Codes C)
    (V : ∀ i, PairCode (Y i)) (pw : ∀ z, 0 < w z)

variable (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t)
    (pB : PolyBound B) (pW : Short W) (fast : BatchFit.Meter.Fast U) (ready : FastPairs V)

include pm pq pt pB pW fast ready

theorem train_fast : ∃ v, PolyBound v ∧ ∀ i,
    Randomize.Meter.RawWithin (Prune.Meter.raw P h U (V i) pw t) v := by
  obtain ⟨p,pp,charged⟩ := fast _ (pt.mul (PolyBound.const 2))
  obtain ⟨b,pb,fee⟩ := gather_fast V pw pt ready
  refine ⟨_,price_poly pm pq pt pB pW pp pb,?_⟩
  intro j z k hk i d
  obtain ⟨load,small⟩ := charged z k hk d
  obtain ⟨cost,len⟩ := fee j z k hk d i
  have eq := (V j).gather_value pw t z k d i
  exact ⟨compile_steps _ _ _ _ _ eq load small cost len,compile_within _ _ _ _ _ eq small _⟩

theorem tagged_fast : ∃ v, PolyBound v ∧ ∀ i,
    Randomize.Meter.FlexWithin (Prune.Meter.flex P h U (V i) pw t) v := by
  obtain ⟨v,pv,fee⟩ := train_fast P h U V pw pm pq pt pB pW fast ready
  exact ⟨v,pv,fun j z k hk i d ↦ ⟨(fee j z k hk i d).1,
    Common.Pack.Keyed.Meter.Builder.constant_within (fee j z k hk i d).2⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
