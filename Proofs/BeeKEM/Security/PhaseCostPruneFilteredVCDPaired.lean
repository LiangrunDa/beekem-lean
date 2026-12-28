module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDDiagonalGrowth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired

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

open Panel (pass_iff over)
open Joint (Pair)

def length (m q : Nat → Nat) (i d : Nat) :=
  BatchFit.trials m q (fun z ↦ Training.count m q i d z+1) (fun _ ↦ 1) d

theorem length_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (i d : Nat) : PolyBound (length m q i d) :=
  BatchFit.trials_poly pm pq ((Training.count_poly pm pq i d).add (PolyBound.const 1))
    (PolyBound.const 1) d

variable {m t : Nat}

def silent (m : Nat) : Trace m := ⟨⟨fun _ ↦ ∅,by simp,by simp⟩,[],false,false⟩

def retain (q k : Nat) (v : Trace m) : Trace m :=
  if verdict k v && possible q k v then v else silent m

def batch (q k : Nat) (Y : Fin t → Pair m) (j : Fin (t*2)) : Trace m :=
  let a : Fin t × Fin 2 := finProdFinEquiv.symm j
  retain q k (Y a.1 (a.2 == 1))

def fail (q k B : Nat) (Y : Fin t → Pair m) : Bool :=
  decide (B ≤ 2*Panel.width q k (batch q k Y))

theorem scored (q k : Nat) (v : Trace m) :
    (verdict k v && possible q k v) = true ↔
      Game.Accept k true v ∧ possible q k v = true := by
  simp only [Bool.and_eq_true,Game.Accept,verdict,Cost.check_iff]

theorem clear (q k : Nat) (v : Trace m) : possible q k (retain q k v) = true := by
  rw [retain]
  split
  · exact ((scored q k v).mp ‹_›).2
  rfl

theorem discarded (q k : Nat) {v : Trace m}
    (no : ¬ (Game.Accept k true v ∧ possible q k v = true)) :
    retain q k v = silent m := ite_eq_right ((scored q k v).not.mpr no)

theorem included (q k : Nat) (Y : Fin t → Pair m) (j : Fin t) :
    Eligible q k (Set.range (batch q k Y)) (Y j) := by
  intro b win legal
  refine ⟨finProdFinEquiv (j,if b then (1 : Fin 2) else (0 : Fin 2)),?_⟩
  have kept : retain q k (Y j b) = Y j b := ite_eq_left ((scored q k _).mpr ⟨win,legal⟩)
  simp only [batch,Equiv.symm_apply_apply]
  cases b <;> exact kept

theorem small {q k B : Nat} {Y : Fin t → Pair m} (ok : fail q k B Y = false) :
    Profiles (observation m q) k B (Set.range (batch q k Y)) := by
  have yes : Panel.pass q k (Panel.width q k (batch q k Y)) (batch q k Y) = true := by
    refine pass_iff.mpr ⟨?_,le_rfl⟩
    rintro _ ⟨j,rfl⟩
    exact clear _ _ _
  obtain ⟨adm,thin⟩ := over yes
  have h := lt_of_not_ge (of_decide_eq_false ok)
  exact (to_profiles thin adm).mono (by omega)

def choice (m q : Nat → Nat) (i d z k : Nat) :=
  Training.plans m q i d z (cap (q z+1) k)

theorem steady (m q : Nat → Nat) (i d z k : Nat)
    {Y : Fin (length m q i d z) → Pair (m z)}
    (ok : fail (q z) (cap (q z+1) k) (budget i z) Y = false) :
    Ready (choice m q i d z k) k (length m q i d z)
      {v | Eligible (q z) k (Cap.short (q z+1)
        (Set.range (batch (q z) (cap (q z+1) k) Y))) v} :=
  Rounds.ready (Peel.Good.shorten (small ok).good) (VCD.positive i z)
    (Rounds.enough m q (rates i) (fun _ ↦ 1) d z (VCD.positive i z))
    (Peel.positive m q (fun _ ↦ 1) (VCD.positive i) d z)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired
