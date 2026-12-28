module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Book

section

variable {m q L W p u : Nat} {F : Feature m q W} {T : Online m q L}
    (P : Suite) (h : Nat) (positive : 0 < L) (D : Feature.Program F) (R : Pack.Meter.Routine T)

def online : Routine (install P h positive F T) where
  slice := Slicer.through
  use := Compile.unrestricted m
  initial i a _ := (Traffic.Guard.routine R D).initial i a
  read i s _ _ xs := (Traffic.Guard.routine R D).read i s xs
  initial_value i a _ := by
    rw [(Traffic.Guard.routine R D).initial_value]
    rfl
  read_value i s _ _ xs := by
    rw [(Traffic.Guard.routine R D).read_value]
    rfl

theorem online_within (fast : D.Within p) (table : R.Within u) :
    (online P h positive D R).Within (onlineCost m q p u) := by
  have cheap : R.Within (p+u) :=
    ⟨fun i a ↦ (table.initial i a).trans (Nat.le_add_left _ _),
      fun i s xs l v ↦ (table.read i s xs l v).trans (Nat.le_add_left _ _)⟩
  have simple : D.Within (p+u) :=
    fun s xs l v ↦ (fast s xs l v).trans (Nat.le_add_right _ _)
  have fit := Traffic.Guard.within R D cheap simple
  exact ⟨fun s xs l v ↦ (Slicer.through_within s xs l v).trans
      ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ _)),
    fun _ _ ↦ (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _),
    fun i a _ ↦ (fit.initial i a).trans (Nat.le_add_left _ _),
    fun i s _ _ xs l v ↦ (fit.read i s xs l v).trans (Nat.le_add_left _ _)⟩

end

variable (P bits h) (H : Book m q L W)

def build (j : Nat) : ByKey.Meter.RawGenerators (H.choices P bits h j) :=
  fun z k _ ↦
    let a := clipped q z k
    let V := H.routine j z a
    let D := H.read j z a
    ⟨online (P z) (h z) (H.positive z) D.value V.value,V.steps+D.steps+8⟩

theorem ready (pm : PolyBound m) (pq : PolyBound q) (fast : H.Fast) :
    ∃ v, PolyBound v ∧ ∀ j, ByKey.Meter.RawWithin (H.build P bits h j) v := by
  obtain ⟨p,u,pp,pu,ok⟩ := fast
  let fee := ((Slicer.price_poly pq).add (PolyBound.const 1)).add
    (Traffic.Guard.price_poly pm pq (pp.add pu))
  refine ⟨_,((pu.add pp).add (PolyBound.const 8)).add fee,?_⟩
  intro j z k hk d
  obtain ⟨x,y,a,b⟩ := ok j z _ (cap_pos (q z+1) hk)
  have speed := online_within (P z) (h z) (H.positive z) _ _ b a
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add x y) 8).trans (Nat.le_add_right _ _),
    fun s xs l v ↦ (speed.slice s xs l v).trans (Nat.le_add_left _ _),
    fun i u ↦ (speed.use i u).trans (Nat.le_add_left _ _),
    fun i u p ↦ (speed.initial i u p).trans (Nat.le_add_left _ _),
    fun i s x y xs l v ↦ (speed.read i s x y xs l v).trans (Nat.le_add_left _ _)⟩

theorem derived_ready (pm : PolyBound m) (pq : PolyBound q) (fast : H.Fast) :
    ∃ v, PolyBound v ∧ ∀ j, ByKey.Meter.FlexWithin (ByKey.Meter.lifted (H.build P bits h j)) v := by
  obtain ⟨v,pv,ok⟩ := H.ready P bits h pm pq fast
  exact ⟨v,pv,fun j z k hk d ↦ ⟨(ok j z k hk d).1,
    Pack.Keyed.Meter.Builder.constant_within (ok j z k hk d).2⟩⟩

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
