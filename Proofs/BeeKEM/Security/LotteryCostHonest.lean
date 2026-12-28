module

public import Proofs.BeeKEM.Security.LotteryCostBackend

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open MeasureTheory IdealSecret Batch.Path Position
open Meter.Actor (Tagged select select_queries)
open Cost (Tick)
open Cost.Path (table_steps table_value)

variable {σ : Type} {P : Suite} {n m q h p : Nat}
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (pad : Bits n)
    (A : Tagged P m n q σ) (k : Nat)

def transcript (x : Draw P m q h) (y : Prefix (Bits n) (q+1))
    (w : Prefix Bool (q+1)) : Tick (Transcript (User m)) :=
  let ids := Cost.Path.table fun i ↦ (⟨Derived.tags x i, 3⟩ : Tick _)
  let player := A ids.value
  let ctrl := setup hh fill g pad x
  let z := player.value.run ctrl.value k (q+1) y w
  ⟨z.value, prepay m q h + ids.steps + player.steps + ctrl.steps + z.steps + 6⟩

theorem run_record (b : Bool) (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) :
    run A (setup hh fill g pad) k b x y =
      let tr := transcript hh fill g pad A k x y (fun _ ↦ b)
      let flag := missed q k tr.value
      ⟨flag.value, tr.steps + flag.steps + 2⟩ := by
  simp only [run, trial, transcript, Nat.add_assoc]
  congr 1
  omega

def cost (m q h p : Nat) := runBound m q h p (budget m q h (Wide.count m q h))

theorem steps (actor : Meter.Actor.Fits A p) (b : Bool) (x : Draw P m q h)
    (y : Prefix (Bits n) (q+1)) :
    (run A (setup hh fill g pad) k b x y).steps ≤ cost m q h p := by
  have serv := setup_steps hh fill g pad x
  unfold run
  dsimp only
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add
  · apply Nat.add_le_add _ serv.1
    apply Nat.add_le_add _ (actor _).1
    exact Nat.add_le_add (le_refl _) (table_steps fun _ ↦ le_rfl)
  exact trial_steps _ _ _ k (setup_value hh fill x g pad) (actor _).2 serv.2 b y

theorem record_steps (actor : Meter.Actor.Fits A p) (x : Draw P m q h)
    (y : Prefix (Bits n) (q+1)) (w : Prefix Bool (q+1)) :
    (transcript hh fill g pad A k x y w).steps ≤ cost m q h p := by
  have serv := setup_steps hh fill g pad x
  unfold transcript
  dsimp only
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add
  · apply Nat.add_le_add _ serv.1
    apply Nat.add_le_add _ (actor _).1
    exact Nat.add_le_add (le_refl _) (table_steps fun _ ↦ le_rfl)
  exact (Meter.Actor.run_steps _ _ k (q+1) (actor _).2 serv.2 y w).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem record_log (x : Draw P m q h) (y : Prefix (Bits n) (q+1)) (w : Prefix Bool (q+1)) :
    let t := (transcript hh fill g pad A k x y w).value
    t.log.length ≤ q+1 ∧ Cost.ViewBound t.log (q+1) :=
  Meter.Actor.run_log _ _ k (q+1) (setup_value hh fill x g pad) y w

theorem cost_poly {m q h p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pp : PolyBound p) :
    PolyBound (fun z ↦ cost (m z) (q z) (h z) (p z)) :=
  run_poly pm pq ph pp (budget_poly pm pq ph (sizes_poly pm pq ph))

variable {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}

theorem record_eq {x : Draw P m q h} (v : Valid K x)
    (room : Nat.clog 2 (q+2) < h) (go : Matches g e f)
    (t : Nat → Bits n) (w : Nat → Bool) :
    (transcript hh fill g pad A k x (restrict (q+1) t) (restrict (q+1) w)).value =
      Public.visible (((generate m q h hh K e).derived f).game.run
        (select A (Derived.tags x)) k w (x,t)) := by
  simp only [transcript, table_value]
  rw [Meter.Actor.run_value _ _ _ _ (setup_value hh fill x g pad), Data.derived_tree]
  exact congrArg (fun d : ReadTree (Bits n) (Transcript (User m)) ↦
    d.eval (Controller.schedule w t))
    (view_eq hh K e x fill k _ v (select_queries A (Derived.tags x)) room g pad go).symm

theorem event_iff {x : Draw P m q h} (v : Valid K x)
    (room : Nat.clog 2 (q+2) < h) (go : Matches g e f) (b : Bool) (t : Nat → Bits n) :
    (run A (setup hh fill g pad) k b x (restrict (q+1) t)).value = true ↔
      (x,t) ∈ Residual.event (clear q k) (generate m q h hh K e) f
        (fun a ↦ select A (Derived.tags a)) k b := by
  rw [run_record]
  dsimp only
  rw [missed_iff]
  exact iff_of_eq (congrArg (Residual.outside (clear q k) k)
    (record_eq hh fill g pad A k v room go t (fun _ ↦ b)))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Sources P Unit) (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (go : Matches g e f)

include v room go

theorem record_law (w : Nat → Bool) (test : Transcript (User m) → Prop) :
    ((draws S m q h).prod (block (uniform n) (q+1))).real
      {z | test (transcript hh fill g pad A k z.1 z.2 (restrict (q+1) w)).value} =
    (SingleChallenge.law (draws S m q h) (uniform n)).real
      {z | test (Public.visible (((generate m q h hh K e).derived f).game.run
        (select A (Derived.tags z.1)) k w z))} := by
  let μ := draws S m q h
  let event := {z : Draw P m q h × Prefix (Bits n) (q+1) |
    test (transcript hh fill g pad A k z.1 z.2 (restrict (q+1) w)).value}
  have mp := (MeasurePreserving.id μ).prod (restrict_preserving (uniform n) (q+1))
  have fst : MeasurePreserving Prod.fst (SingleChallenge.law μ (uniform n)) μ :=
    measurePreserving_fst
  rw [← mp.measureReal_preimage (Set.to_countable event).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  exact (fst.quasiMeasurePreserving.ae (valid S m q h v)).mono fun z vz ↦
    iff_of_eq (congrArg test (record_eq hh fill g pad A k vz room go z.2 w))

theorem law (b : Bool) :
    rate A (setup hh fill g pad) k S b =
      Residual.missed (clear q k) hh K e f S (select A) k b := by
  let μ := draws S m q h
  let test := {x : Draw P m q h × Prefix (Bits n) (q+1) |
    (run A (setup hh fill g pad) k b x.1 x.2).value = true}
  have mp := (MeasurePreserving.id μ).prod (restrict_preserving (uniform n) (q+1))
  have fst : MeasurePreserving Prod.fst (SingleChallenge.law μ (uniform n)) μ :=
    measurePreserving_fst
  unfold rate
  rw [← mp.measureReal_preimage (Set.to_countable test).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  exact (fst.quasiMeasurePreserving.ae (valid S m q h v)).mono fun z vz ↦
    event_iff hh fill g pad A k vz room go b z.2

theorem exact_gap :
    diff (rate A (setup hh fill g pad) k S) = Residual.gap (clear q k) hh K e f S (select A) k :=
  congrArg diff (funext (law hh fill g pad A k S v room go))

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
