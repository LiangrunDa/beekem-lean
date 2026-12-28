module

public import Proofs.BeeKEM.Security.PhaseCostPrunePlan
public import Proofs.BeeKEM.Security.PhaseCostBatchFamily
public import Proofs.BeeKEM.Security.PhaseLearningPruneFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter

open Wide Wide.Select
open Lottery (Short)
open Joint.Meter (PairCode)
open BatchFit.Meter (Codes Fast)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)

variable {bits m q h N B W w t : Nat → Nat} {C : BatchFit.Plans bits m q N B W}
    {Y : Joint.Records bits m q N w}

variable (P : Nat → Suite) (h : Nat → Nat) (U : Codes C)
    (V : PairCode Y) (pw : ∀ z, 0 < w z)

def raw (t : Nat → Nat) : RawGenerators (size w t) (fit P h C Y pw t) :=
  fun z k i d ↦ compile (P z) (h z) k (U z k d) (V.gather pw t z k d i)
    (V.gather_value pw t z k d i)

def flex (t : Nat → Nat) :
    FlexGenerators (size w t) (fun i ↦ ByKey.lift (fit P h C Y pw t i)) :=
  Randomize.Meter.lifted (raw P h U V pw t)

variable (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t)
    (pB : PolyBound B) (pW : Short W) (fast : Fast U) (ready : V.Fast)

include pm pq pt pB pW fast ready

theorem raw_fast : RawFast (raw P h U V pw t) := by
  obtain ⟨p,pp,charged⟩ := fast _ (pt.mul (PolyBound.const 2))
  obtain ⟨b,pb,fee⟩ := V.gather_fast pw pt ready
  refine ⟨_,price_poly pm pq pt pB pW pp pb,?_⟩
  intro z k hk i d
  obtain ⟨load,small⟩ := charged z k hk d
  obtain ⟨cost,len⟩ := fee z k hk d i
  have eq := V.gather_value pw t z k d i
  exact ⟨compile_steps _ _ _ _ _ eq load small cost len,compile_within _ _ _ _ _ eq small _⟩

theorem flex_fast : FlexFast (flex P h U V pw t) :=
  Randomize.Meter.lifted_fast _ (raw_fast P h U V pw pm pq pt pB pW fast ready)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Meter
