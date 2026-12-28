module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingMean

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (TraceCode TapeCode Primitive every_valid)
open Lottery (RawPolicy FlexPolicy Short)
open Cost (Tick ViewBound)
open BatchFit.Meter (Codes Fast)
open Pack.Keyed.Meter (Routine)
open Pack.Meter (Slicer)
open Randomize.Meter (RawGenerators RawFast FlexGenerators FlexFast)

open Learning.Meter (Generator)
open Pack.Keyed.Meter (Builder)

variable {bits m q h w t B W : Nat → Nat} {Y : Nat → Pairs bits m q w}

def Bounded (V : ∀ j, TraceCode (records (Y j))) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k, 1 ≤ k → ∀ d s,
    ((V j).draw z k d s).steps ≤ p z ∧
    (logs (Y j) z k s).log.length ≤ q z+1 ∧ ViewBound (logs (Y j) z k s).log (q z+1)

theorem arrays (V : ∀ j, TraceCode (records (Y j))) (pw : ∀ z, 0 < w z)
    (pt : PolyBound t) (ready : Bounded V) :
    ∃ p, PolyBound p ∧ ∀ j z k, 1 ≤ k → ∀ d s,
      let v := (V j).gather (width_pos bits q pw) t z k d s
      v.steps ≤ p z ∧ TraceCode.Sized (q z) v.value := by
  obtain ⟨p,pp,fee⟩ := ready
  refine ⟨_,Generator.array_poly pt pp,?_⟩
  intro j z k hk d s
  dsimp only
  rw [TraceCode.gather_value]
  refine ⟨?_,fun a ↦ (fee j z k hk d (finFunctionFinEquiv.symm s a)).2⟩
  exact Generator.array_steps ((V j).once (width_pos bits q pw) z k d) (Equiv.refl (Fin (t z)))
    (fun i ↦ (fee j z k hk d i).1) s

section Programs

variable {C : Choices m q B W}
    (P : Nat → Suite) (h : Nat → Nat) (U : Codes (extend bits C))
    (V : ∀ j, TraceCode (records (Y j))) (pw : ∀ z, 0 < w z)
    (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t) (pB : PolyBound B)
    (pW : Short W) (cheap : Fast U) (ready : Bounded V)

include pm pq pt pB pW cheap ready

theorem raw_uniform : ∃ v, PolyBound v ∧ ∀ j,
    Randomize.Meter.RawWithin (raw P h U (V j) pw t) v := by
  obtain ⟨p,pp,charged⟩ := cheap _ pt
  obtain ⟨b,pb,fee⟩ := arrays V pw pt ready
  have log := ((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)
  refine ⟨_,(log.add (price_poly pm pq pt pB pW pp pb)).add (PolyBound.const 2),?_⟩
  intro j z k hk i d
  apply clipped_within _ _ _ hk
  intro a ha
  obtain ⟨load,small⟩ := charged z a ha d
  obtain ⟨cost,len⟩ := fee j z a ha d i
  exact ⟨compile_steps _ _ _ _ _ _ load small cost len,compile_within _ _ _ _ _ _ small _⟩

theorem flex_uniform : ∃ v, PolyBound v ∧ ∀ j,
    Randomize.Meter.FlexWithin (flex P h U (V j) pw t) v := by
  obtain ⟨p,pp,fee⟩ := raw_uniform P h U V pw pm pq pt pB pW cheap ready
  exact ⟨p,pp,fun j z k hk i d ↦ ⟨(fee j z k hk i d).1,
    Builder.constant_within (fee j z k hk i d).2⟩⟩

end Programs

variable {P : Nat → Suite} {σ : Nat → Type} {X : Drawers P m q h w}
    (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK)
    (g : ∀ z, MapKey (P z) (bits z)) (pad : ∀ z, Bits (bits z))
    (A : Nat → DerivedCode P bits m q σ) (V : TapeCode X)
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (valid : ∀ z i, Valid (K z) (X z i))
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (go : ∀ z, Wide.Select.Matches (g z) (e z) (f z))

theorem simulate_uniform (pb : PolyBound bits)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (cheap : V.Fast) (actor : ∃ u, PolyBound u ∧ ∀ j, FlexPrice u (A j)) :
    Bounded (fun j ↦ simulate hh fill g pad (A j) V valid room go) := by
  obtain ⟨p,pp,cost⟩ := cheap
  obtain ⟨u,pu,fee⟩ := actor
  have one := Lottery.Audit.Honest.cost_poly pm pq ph pu
  refine ⟨_,(((Phase.Meter.read_poly pb (pq.add (PolyBound.const 1))).add pp).add one).add
    (PolyBound.const 6),?_⟩
  intro j z k _ d i
  let T := simulate hh fill g pad (A j) V valid room go
  refine ⟨replay_steps _ _ _ _ _ _ _ _ (cost z) (fee j z),?_⟩
  change (records _ z k d i).log.length ≤ _ ∧ ViewBound (records _ z k d i).log _
  rw [← T.correct z k d i]
  exact replay_log _ _ _ _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
