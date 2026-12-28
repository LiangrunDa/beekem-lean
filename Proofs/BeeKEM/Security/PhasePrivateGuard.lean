module

public import Proofs.BeeKEM.Security.LiveMonitorCode
public import Proofs.BeeKEM.Security.PhasePrivateStop

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ τ : Nat → Type}

abbrev Policies (P : Nat → Suite) (bits m : Nat → Nat) (τ : Nat → Type) :=
  ∀ z, Policy (User (m z)) (Controller.Reply (bits z) (Reply (User (m z)) (P z))) (τ z)

def Affordable (q : Nat → Nat) (F : Policies P bits m τ) :=
  ∃ p, PolyBound p ∧ ∀ z, (F z).Within (q z+1) (p z)

def checking (τ σ : Nat → Type) := fun z ↦ Policy.State (τ z) (σ z)

variable (F : Policies P bits m τ)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def rawGuard (q : Nat → Nat) (b : Bool) : Original P bits m (checking τ σ) r :=
  fun z u ↦ ⟨(F z).code b (A z u).value (q z+1),(A z u).steps+1⟩

def flexGuard (b : Bool) : Tagged P bits m q (checking τ σ) r :=
  fun z u ↦ ⟨fun tags ↦
    let a := (T z u).value tags
    ⟨(F z).code b a.value (q z+1),a.steps+1⟩,(T z u).steps+1⟩

variable {F A T}

theorem RawFast.guard (pay : Affordable q F) (fast : RawFast q A) (b : Bool) :
    RawFast q (rawGuard F A q b) := by
  obtain ⟨v,pv,cost⟩ := pay
  obtain ⟨⟨p,pp,start⟩,u,pu,fee⟩ := fast
  exact ⟨⟨_,pp.add (PolyBound.const 1),fun z i ↦ Nat.add_le_add_right (start z i) 1⟩,
    _,((pu.add pu).add pv).add (PolyBound.const 7),fun z i ↦ (cost z).code b (fee z i)⟩

theorem FlexFast.guard (pay : Affordable q F) (fast : FlexFast T) (b : Bool) :
    FlexFast (flexGuard F T b) := by
  obtain ⟨v,pv,cost⟩ := pay
  obtain ⟨⟨p,pp,start⟩,u,pu,fee⟩ := fast
  refine ⟨⟨_,pp.add (PolyBound.const 1),fun z i ↦ Nat.add_le_add_right (start z i) 1⟩,
    _,((pu.add pu).add pv).add (PolyBound.const 7),fun z i a ↦ ⟨?_,(cost z).code b (fee z i a).2⟩⟩
  have price := (fee z i a).1
  change ((T z i).value a).steps + 1 ≤ u z + u z + v z + 7
  omega

variable (F A T) (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem rawActor_guard (q : Nat → Nat) (z : Nat) (u : Bits (r z)) (b : Bool) :
    (read (rawGuard F A q b) z u).value.player (q z+1) =
      (F z).apply b ((read A z u).value.player (q z+1)) :=
  (F z).realizes b (read A z u).value _

theorem flexActor_guard (z : Nat) (u : Bits (r z)) (b : Bool) (ids : Wide.Slot (q z) → (P z).PK) :
    Actor.select (read (flexGuard F T b) z u).value ids =
      (F z).apply b (Actor.select (read T z u).value ids) :=
  (F z).realizes b ((read T z u).value ids).value _

open Live.Monitor (Stops Keeps)

theorem rawStops (q : Nat → Nat) (z k : Nat) :
    Stops (rawGame S hh m q r z) (rawActor A q z) (fun b ↦ rawActor (rawGuard F A q b) q z) k := by
  intro b x
  simp only [rawGame,rawActor,run,rawActor_guard]
  exact (F z).stops _ _ _ b x.2

theorem flexStops (z k : Nat) :
    Stops (flexGame S hh m q r z) (flexActor T z) (fun b ↦ flexActor (flexGuard F T b) z) k := by
  intro b x
  simp only [flexGame,flexActor,run,Source.compiled_run,flexActor_guard]
  exact (F z).stops _ _ _ b x.2

theorem rawKeeps (q : Nat → Nat) (z k : Nat) :
    Live.Monitor.Keeps (rawGame S hh m q r z) (rawActor A q z) (fun b ↦ rawActor (rawGuard F A q b) q z) k := by
  intro b x
  simp only [rawGame,rawActor,run]
  intro h
  exact (Agreement.stable_of_prefix _ _ _ _ _ _ h).safe

theorem flexKeeps (z k : Nat) :
    Live.Monitor.Keeps (flexGame S hh m q r z) (flexActor T z) (fun b ↦ flexActor (flexGuard F T b) z) k := by
  intro b x
  simp only [flexGame,flexActor,run,Source.compiled_run]
  intro h
  exact (Agreement.stable_derived_of_prefix _ _ _ _ _ _ _ h).safe

end Proofs.BeeKEM.Security.Live.Phase.Private
