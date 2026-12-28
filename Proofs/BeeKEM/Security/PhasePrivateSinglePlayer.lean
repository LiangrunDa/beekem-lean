module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

variable {P : Nat → Suite} {bits m q h r N : Nat → Nat} {σ : Nat → Type}

variable (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def coins (bits q : Nat → Nat) (z : Nat) :=
  Nat.clog 2 (q z+1) + bits z * (q z+1)

theorem coins_poly (pb : PolyBound bits) (pq : PolyBound q) : PolyBound (coins bits q) :=
  (pq.add (PolyBound.const 1)).clog_two.add (pb.mul (pq.add (PolyBound.const 1)))

def code (bits q : Nat → Nat) (z : Nat) :
    Fin (count (coins bits q) z) ≃ Phase.Seed (bits z) (half (q z)) (q z+1) :=
  finCongr (pow_add 2 _ _)

abbrev State (P : Nat → Suite) (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Phase.Meter.State (User (m z)) (P z) (σ z)

def raw (q : Nat → Nat) (B : Original P bits m σ r) (k : Nat) :
    Original P bits m (State P m σ) (Extra.width r (coins bits q)) :=
  fun z i ↦
    let v := Extra.unpack r (coins bits q) z i.val
    let c := B z v.1
    let d := Phase.Meter.staged (program (q z)) k (code bits q z v.2) c.value
    ⟨d.value,c.steps+d.steps+(r z+coins bits q z+8)⟩

def flex (k : Nat) : Tagged P bits m q (State P m σ) (Extra.width r (coins bits q)) :=
  fun z i ↦
    let v := Extra.unpack r (coins bits q) z i.val
    let c := T z v.1
    let d := Phase.Meter.marked (program (q z)) k (code bits q z v.2) c.value
    ⟨d.value,c.steps+d.steps+(r z+coins bits q z+8)⟩

theorem raw_value (q : Nat → Nat) (k z : Nat) (i : Fin (count r z))
    (v : Fin (count (coins bits q) z)) :
    rawPlayer q (raw q A k) (Extra.join r (coins bits q) z (i,v)).val z =
      Phase.stage (schedule (q z)) k (code bits q z v) (rawPlayer q A i.val z) := by
  unfold rawPlayer Actor.originals
  rw [fix_eq, fix_eq]
  simp only [raw, Extra.unpack_join, Phase.Meter.staged_value]

theorem flex_value (k z : Nat) (i : Fin (count r z)) (v : Fin (count (coins bits q) z)) (t) :
    flexPlayer (flex T k) (Extra.join r (coins bits q) z (i,v)).val z t =
      Phase.stage (schedule (q z)) k (code bits q z v) (flexPlayer T i.val z t) := by
  unfold flexPlayer Actor.tagged
  rw [fix_eq, fix_eq]
  simp only [flex, Extra.unpack_join, Phase.Meter.marked_value]

def RawOnce (q : Nat → Nat) (B : Original P bits m σ r) :=
  ∀ z i, Once (rawPlayer q B i z)

def FlexOnce := ∀ z i t, Once (flexPlayer T i z t)

theorem raw_once (q : Nat → Nat) (k : Nat) : RawOnce q (raw q A k) := by
  intro z i
  unfold rawPlayer Actor.originals fix
  simp only [raw, Phase.Meter.staged_value]
  exact once _ (tiny _) _ _ _

theorem flex_once (k : Nat) : FlexOnce (flex T k) := by
  intro z i t
  unfold flexPlayer Actor.tagged fix
  simp only [flex, Phase.Meter.marked_value]
  exact once _ (tiny _) _ _ _

theorem raw_ready (pb : PolyBound bits) (pq : PolyBound q) (pr : PolyBound r)
    (active : RawFast q A) : RawReady q (raw q A) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := active
  have pQ := pq.add (PolyBound.const 1)
  have aux := Phase.Meter.setup_poly pb (Lottery.short_pow pQ.clog_two) pQ (PolyBound.const 8)
  refine ⟨⟨_,(pp.add (aux.add (PolyBound.const 5))).add
    ((pr.add (coins_poly pb pq)).add (PolyBound.const 8)),fun k z i ↦ ?_⟩,
    _,Phase.Meter.price_poly pQ pu (PolyBound.const 9),fun k z i ↦ ?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add (setup z _)
      (Phase.Meter.staged_steps _ _ _ _ (within (q z)))) _
  · exact Phase.Meter.staged_within _ _ _ _ (fee z _)

theorem flex_ready (pb : PolyBound bits) (pq : PolyBound q) (pr : PolyBound r)
    (active : FlexFast T) : FlexReady (flex T) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,fee⟩ := active
  have pQ := pq.add (PolyBound.const 1)
  have aux := Phase.Meter.setup_poly pb (Lottery.short_pow pQ.clog_two) pQ (PolyBound.const 8)
  refine ⟨⟨_,(pp.add (aux.add (PolyBound.const 5))).add
    ((pr.add (coins_poly pb pq)).add (PolyBound.const 8)),fun k z i ↦ ?_⟩,
    _,Phase.Meter.price_poly pQ pu (PolyBound.const 9),fun k z i ↦ ?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add (setup z _)
      (Phase.Meter.marked_steps _ _ _ _ (within (q z)))) _
  · exact Phase.Meter.marked_within _ _ _ _ (fee z _)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
