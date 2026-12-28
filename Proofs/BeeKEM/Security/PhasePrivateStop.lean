module

public import Proofs.BeeKEM.Security.LiveStopCode
public import Proofs.BeeKEM.Security.PhasePrivateFee
public import Proofs.BeeKEM.Security.PhasePrivateScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Learning.BatchFit.Prune.Sampling (Setup)
open MeasureTheory
open scoped ENNReal

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r) (b : Bool)

def withBudget (σ : Nat → Type) := fun z ↦ Nat × σ z

def rawStop (q : Nat → Nat) (b : Bool) : Original P bits m (withBudget σ) r :=
  fun z u ↦ ⟨Stop.code b (A z u).value (q z+1),(A z u).steps+1⟩

def flexStop (b : Bool) : Tagged P bits m q (withBudget σ) r :=
  fun z u ↦ ⟨fun tags ↦
    let a := (T z u).value tags
    ⟨Stop.code b a.value (q z+1),a.steps+1⟩,(T z u).steps+1⟩

theorem raw_actor_stop (q : Nat → Nat) (z : Nat) :
    rawActor (rawStop A q b) q z = Stop.player b (rawActor A q z) := by
  unfold rawActor actor
  rw [Stop.tagged]
  exact congrArg Tag.compile (funext fun u ↦ Stop.realizes b (read A z u).value _)

theorem flex_actor_stop (z : Nat) :
    flexActor (flexStop T b) z = Stop.player b (flexActor T z) := by
  unfold flexActor actor
  rw [Stop.tagged]
  refine congrArg Tag.compile (funext fun u ↦ ?_)
  rw [Stop.tagged]
  exact congrArg Tag.compile (funext fun t ↦ Stop.realizes b ((read T z u).value t).value _)

variable {A T}

theorem RawFast.stop (fast : RawFast q A) : RawFast q (rawStop A q b) := by
  obtain ⟨⟨p,pp,init⟩,u,pu,fee⟩ := fast
  exact ⟨⟨_,pp.add (PolyBound.const 1),fun z i ↦ Nat.add_le_add_right (init z i) 1⟩,
    _,pu.add (PolyBound.const 5),fun z i ↦ Stop.within b (fee z i)⟩

theorem FlexFast.stop (fast : FlexFast T) : FlexFast (flexStop T b) := by
  obtain ⟨⟨p,pp,init⟩,u,pu,fee⟩ := fast
  exact ⟨⟨_,pp.add (PolyBound.const 1),fun z i ↦ Nat.add_le_add_right (init z i) 1⟩,
    _,pu.add (PolyBound.const 5),fun z i t ↦
      ⟨Nat.add_le_add (fee z i t).1 (by decide),Stop.within b (fee z i t).2⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

noncomputable def rawRisk (q : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z (Stop.ideal (rawGame S hh m q r z) k (rawActor A q z))

noncomputable def flexRisk (z k : Nat) : ℝ≥0∞ :=
  distribution S m q h r z (Stop.ideal (flexGame S hh m q r z) k (flexActor T z))

theorem raw_stop_bound (rare : UniformSmall (rawRisk S hh A q))
    (ok : ∀ v, UniformSmall (rawKI S hh (rawStop A q v) q)) :
    UniformSmall (rawKI S hh A q) := by
  refine (((ok false).add (ok true)).add rare).mono fun z k _ ↦ ?_
  simp only [rawKI,raw_actor_stop]
  exact (Stop.sandwich _ k (rawActor A q z)).bound _

theorem flex_stop_bound (rare : UniformSmall (flexRisk S hh T))
    (ok : ∀ v, UniformSmall (flexKI S hh (flexStop T v))) :
    UniformSmall (flexKI S hh T) := by
  refine (((ok false).add (ok true)).add rare).mono fun z k _ ↦ ?_
  simp only [flexKI,flex_actor_stop]
  exact (Stop.sandwich _ k (flexActor T z)).bound _

end Proofs.BeeKEM.Security.Live.Phase.Private
