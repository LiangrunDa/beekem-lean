module

public import Proofs.BeeKEM.PPT.Row
public import Proofs.BeeKEM.Security.PhaseTrafficScanIntervals

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window Phase.Traffic
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Lottery.Retry (mean mean_const)

def mirrorRows (m q : Nat → Nat) (d : Nat) : Nat → Nat :=
  Bands.Mirror.sizes m q d

def mirrorBook (m q : Nat → Nat) (d : Nat) :
    Book m q (mirrorRows m q d) (fun z ↦ m z + 2) :=
  Book.fixed (ScanRows.Intervals.tables m q d)

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {d : Nat}

theorem mirror_poly (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (mirrorRows m q d) :=
  Bands.Mirror.total_poly pm pq d

def Tested (d : Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (Y : Training.Panel.Players P bits m q) : Prop :=
  ∀ a j z ω b, 1 ≤ a →
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
    Game.Accept a true t → Bands.Mirror.Test d (q z) a t

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {Y : Training.Panel.Players P bits m q}

theorem Tested.pass (ok : Tested d hh S f Y) (a j z : Nat)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool) (ha : 1 ≤ a) :
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
    Game.Accept a true t → (mirrorBook m q d).Pass j z a t := by
  intro t hit
  have re : Replayed t := Replayed.derived _ _ _ _ _ _ _
  exact Book.register re (ScanRows.tested (ok a j z ω b ha hit) re.serial)

theorem Tested.of_schedule
    (schedule : ∀ a j z ω b, 1 ≤ a →
      let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
      Game.Accept a true t → (Scan.leaks t.log).length ≤ d ∧ Phase.Traffic.Scheduled t.dag t.log) :
    Tested d hh S f Y := by
  intro a j z ω b ha t hit
  obtain ⟨small, order⟩ := schedule a j z ω b ha hit
  have log : Timing.EntryLog t.dag t.log := Timing.entries_derived _ _ _ _ _ _
  have re : Replayed t := Replayed.derived _ _ _ _ _ _ _
  have clear := order.common log hit.1 (q z) (Common.all (m z))
  exact ⟨clear, Bands.Mirror.min_of_enough re.serial clear (Bands.Concise.of_count log small)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem mirror_zero (r : Nat → Nat) (ok : Tested d hh S f Y) (z k : Nat) (hk : 1 ≤ k) :
    (mirrorBook m q d).residual hh S f r Y z k = 0 := by
  have none (j : Nat) (b : Bool) :
      {ω | let a := Phase.cap (q z + 1) k
           let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
           Game.Accept a true t ∧ ¬ (mirrorBook m q d).Pass j z a t} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨hit, miss⟩
    exact miss (ok.pass _ j z ω b (Phase.cap_pos _ hk) hit)
  unfold Book.residual Phase.Randomize.avg
  refine (congrArg mean (funext fun j ↦ ?_)).trans (mean_const (Phase.Private.positive r z) 0)
  simp [Book.lost, BatchFit.Prune.Cap.amount, none, diff]

end Proofs.BeeKEM.Security.PPT
