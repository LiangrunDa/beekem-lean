module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingPlan
public import Proofs.BeeKEM.Security.PhaseCostLearningBatch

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

open Lottery.Audit.Honest (transcript record_eq record_log record_steps)
open Phase.Meter (readTicket ticket_steps readCost read_poly)

section One

variable {P : Suite} {σ : Type} {n m q h w p u : Nat}
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Actor.Tagged P m n q σ) (X : Fin w → Tick (Draw P m q h))
    (k : Nat) (i : Seed n w (q+1))

def replay : Tick (Trace m) :=
  let index := readTicket n w (q+1) i
  let x := X index.value.1
  let y := Position.restrict (q+1) (cat index.value.2 (fun _ _ ↦ false))
  let v := transcript hh fill g pad A k x.value y (Position.restrict (q+1) (fun _ ↦ false))
  ⟨v.value,index.steps+x.steps+v.steps+6⟩

theorem replay_value {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (valid : ∀ j, Valid K (X j).value) (room : Nat.clog 2 (q+2) < h)
    (go : Wide.Select.Matches g e f) :
    (replay hh fill g pad A X k i).value =
      Joint.run k (generate m q h hh K e) f (Actor.select A)
        (sample (Q := q+1) (fun j ↦ (X j).value) i) false := by
  simp only [replay,Phase.Meter.ticket_value]
  exact record_eq hh fill g pad A k (valid _) room go _ _

def replayBound (n m q h p u : Nat) :=
  readCost n (q+1)+p+Lottery.Audit.Honest.cost m q h u+6

theorem replay_steps (cost : ∀ j, (X j).steps ≤ p) (actor : Actor.Fits A u) :
    (replay hh fill g pad A X k i).steps ≤ replayBound n m q h p u :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (ticket_steps i) (cost _))
    (record_steps _ _ _ _ _ _ actor _ _ _)) _

theorem replay_log :
    let v := (replay hh fill g pad A X k i).value
    v.log.length ≤ q+1 ∧ ViewBound v.log (q+1) :=
  record_log hh fill g pad A _ _ _ _

end One

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h w : Nat → Nat}
    {X : Drawers P m q h w}

def records (Y : Pairs bits m q w) :
    Records bits m q (fun _ ↦ 1) (widthOf bits q w) :=
  fun z k _ ↦ logs Y z k

variable (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK)
    (g : ∀ z, MapKey (P z) (bits z)) (pad : ∀ z, Bits (bits z))
    (A : DerivedCode P bits m q σ) (V : TapeCode X)
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (valid : ∀ z i, Valid (K z) (X z i))
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (go : ∀ z, Wide.Select.Matches (g z) (e z) (f z))

def simulate : TraceCode (records (runs hh K e f (Actor.tagged A) X)) where
  draw z k _ i := replay (hh z) (fill z) (g z) (pad z) (A z) (V.draw z) k i
  correct z k _ i := by
    have legit : ∀ j, Valid (K z) (V.draw z j).value := by
      intro j
      rw [V.correct]
      exact valid z j
    refine (replay_value (hh z) (fill z) (g z) (pad z) (A z) (V.draw z) k i
      legit (room z) (go z)).trans ?_
    simp only [V.correct]
    rfl

theorem simulate_fast (pb : PolyBound bits)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (cheap : V.Fast) (actor : ∃ u, PolyBound u ∧ FlexPrice u A) :
    (simulate hh fill g pad A V valid room go).price := by
  obtain ⟨p,pp,cost⟩ := cheap
  obtain ⟨u,pu,fee⟩ := actor
  let T := simulate hh fill g pad A V valid room go
  have one := Lottery.Audit.Honest.cost_poly pm pq ph pu
  refine ⟨_,(((read_poly pb (pq.add (PolyBound.const 1))).add pp).add one).add
    (PolyBound.const 6),?_⟩
  intro z k _ d i
  refine ⟨replay_steps _ _ _ _ _ _ _ _ (cost z) (fee z),?_⟩
  rw [← T.correct z k d i]
  exact replay_log _ _ _ _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
