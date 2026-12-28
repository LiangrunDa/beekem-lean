module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSecure
public import Proofs.BeeKEM.Security.LiveAgreementWindowsOnly
public import Proofs.BeeKEM.Security.PhasePrivateGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ τ : Nat → Type}

open Agreement.Observe.Windows (latest latest_safe)
open Agreement.Observe.Windows.Only (policy player)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune
open Learning.BatchFit.Prune.Filtered.VCD.Input

variable (P bits m) (a : Nat)

def guard : Policies P bits m (fun z ↦ Agreement.Observe.State (User (m z))) :=
  fun z ↦ policy (m z) a

variable {P bits m} (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def plainOnly (q : Nat → Nat) (A : Original P bits m σ r) (a : Nat) :=
  rawGuard (guard P bits m a) A q false

def tagOnly (T : Tagged P bits m q σ r) (a : Nat) :=
  flexGuard (guard P bits m a) T false

theorem raw_ready (pq : PolyBound q) (active : RawFast q A) :
    RawReady q (plainOnly q A) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := active
  have n := pq.add (PolyBound.const 1)
  have test := Agreement.Observe.protect_poly n (Cost.check_poly n n)
  refine ⟨⟨_,pp.add (PolyBound.const 1),fun _ z i ↦ Nat.add_le_add_right (setup z i) 1⟩,
    _,((pu.add pu).add test).add (PolyBound.const 7),?_⟩
  intro a z i
  exact (Agreement.Observe.Windows.Only.within _ (m z) a (q z+1)).code false (fee z i)

theorem flex_ready (pq : PolyBound q) (active : FlexFast T) :
    FlexReady (tagOnly T) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := active
  have n := pq.add (PolyBound.const 1)
  have test := Agreement.Observe.protect_poly n (Cost.check_poly n n)
  refine ⟨⟨_,pp.add (PolyBound.const 1),fun _ z i ↦ Nat.add_le_add_right (setup z i) 1⟩,
    _,((pu.add pu).add test).add (PolyBound.const 7),?_⟩
  intro a z i tags
  refine ⟨?_,(Agreement.Observe.Windows.Only.within _ (m z) a (q z+1)).code false (fee z i tags).2⟩
  have le := (fee z i tags).1
  change ((T z i).value tags).steps+1 ≤ u z+u z+_+7
  omega

theorem fixed_raw (q : Nat → Nat) (j z : Nat) :
    rawPlayer q (plainOnly q A a) j z = Agreement.Observe.Windows.Only.player a (rawPlayer q A j z) :=
  (guard P bits m a z).realizes false (fix A j z) _

theorem fixed_flex (j z : Nat) (u : Wide.Slot (q z) → (P z).PK) :
    flexPlayer (tagOnly T a) j z u = Agreement.Observe.Windows.Only.player a (flexPlayer T j z u) :=
  (guard P bits m a z).realizes false ((fix T j z) u).value _

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last
