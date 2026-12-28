module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

def original (q : Nat → Nat) (b : Bool) (A : Original P bits m σ r) :
    Original P bits m (fun z ↦ Nat × σ z) r :=
  fun z i ↦ ⟨compile (q z+1) b (A z i).value,(A z i).steps+1⟩

def tagged (b : Bool) (T : Tagged P bits m q σ r) :
    Tagged P bits m q (fun z ↦ Nat × σ z) r :=
  fun z i ↦ ⟨fun t ↦
    let a := (T z i).value t
    ⟨compile (q z+1) b a.value,a.steps+1⟩,(T z i).steps+1⟩

theorem original_fast (b : Bool) {A : Original P bits m σ r} (act : RawFast q A) :
    RawFast q (original q b A) := by
  obtain ⟨⟨p,pp,run⟩,u,pu,ok⟩ := act
  exact ⟨⟨_,pp.add (PolyBound.const 1),fun z i ↦ Nat.add_le_add_right (run z i) 1⟩,
    _,pu.add (PolyBound.const 5),fun z i ↦ within b (ok z i)⟩

theorem tagged_fast (b : Bool) {T : Tagged P bits m q σ r} (act : FlexFast T) :
    FlexFast (tagged b T) := by
  obtain ⟨⟨p,pp,run⟩,u,pu,ok⟩ := act
  refine ⟨⟨_,pp.add (PolyBound.const 1),fun z i ↦ Nat.add_le_add_right (run z i) 1⟩,
    _,pu.add (PolyBound.const 5),fun z i t ↦ ⟨?_,within b (ok z i t).2⟩⟩
  exact (Nat.add_le_add_right (ok z i t).1 1).trans (by omega)

theorem original_ready (b : Bool) {A : Nat → Original P bits m σ r}
    (act : Window.RawReady q A) : Window.RawReady q (fun a ↦ original q b (A a)) := by
  obtain ⟨⟨p,pp,run⟩,u,pu,ok⟩ := act
  exact ⟨⟨_,pp.add (PolyBound.const 1),fun a z i ↦ Nat.add_le_add_right (run a z i) 1⟩,
    _,pu.add (PolyBound.const 5),fun a z i ↦ within b (ok a z i)⟩

theorem tagged_ready (b : Bool) {T : Nat → Tagged P bits m q σ r} (act : Window.FlexReady T) :
    Window.FlexReady (fun a ↦ tagged b (T a)) := by
  obtain ⟨⟨p,pp,run⟩,u,pu,ok⟩ := act
  refine ⟨⟨_,pp.add (PolyBound.const 1),fun a z i ↦ Nat.add_le_add_right (run a z i) 1⟩,
    _,pu.add (PolyBound.const 5),fun a z i t ↦ ⟨?_,within b (ok a z i t).2⟩⟩
  exact (Nat.add_le_add_right (ok a z i t).1 1).trans (by omega)

def raw (b : Bool) (q : Nat → Nat) (A : Original P bits m σ r) (a : Nat) :=
  original q b (Window.Last.plainOnly q A a)

def flex (b : Bool) (T : Tagged P bits m q σ r) (a : Nat) :=
  tagged b (Window.Last.tagOnly T a)

variable (b : Bool) (q) (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

theorem raw_ready (pq : PolyBound q) (act : RawFast q A) :
    Window.RawReady q (raw b q A) :=
  original_ready b (Window.Last.raw_ready A pq act)

theorem flex_ready (pq : PolyBound q) (act : FlexFast T) :
    Window.FlexReady (flex b T) :=
  tagged_ready b (Window.Last.flex_ready T pq act)

theorem original_eq (j z : Nat) :
    rawPlayer q (original q b A) j z = vote b (rawPlayer q A j z) :=
  player_eq _ _ _

theorem tagged_eq (j z : Nat) (t : Wide.Slot (q z) → (P z).PK) :
    flexPlayer (tagged b T) j z t = vote b (flexPlayer T j z t) :=
  player_eq _ _ _

theorem fixed_raw (a j z : Nat) :
    rawPlayer q (raw b q A a) j z =
      vote b (Agreement.Observe.Windows.Only.player a (rawPlayer q A j z)) := by
  rw [raw,original_eq,Window.Last.fixed_raw]

theorem fixed_flex (a j z : Nat) (t : Wide.Slot (q z) → (P z).PK) :
    flexPlayer (flex b T a) j z t =
      vote b (Agreement.Observe.Windows.Only.player a (flexPlayer T j z t)) := by
  rw [flex,tagged_eq,Window.Last.fixed_flex]

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
