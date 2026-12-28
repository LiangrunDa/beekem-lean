module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCounterPoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

namespace Personal

open Online.Adaptive.Ordinal (index index_eq target_le issued_le)
open Branching (fits)
open Family.Disclosure.Reads.ByRequest.Share.Paid (constant)

open Online.Adaptive
open Storage.Many (Follows)

variable {y : Transcript (User m)}

theorem count_eq (same : OperationTrace.Same t y) (j : Slot q) (b : User m) :
    Ordinal.count t j b = Ordinal.count y j b := by
  unfold Ordinal.count Timing.counter
  rw [same.dag]
  congr 1
  ext a
  simp only [mem_filter,Scan.mem_updates,same.update]

theorem chart_eq (same : OperationTrace.Same t y) (D : Chart m q) :
    D.policy.atLog t = D.policy.atLog y := by
  suffices D.policy.rows t = D.policy.rows y from congrArg D.policy.mask this
  funext j
  change (D.row t j).value = (D.row y j).value
  rw [Bool.eq_iff_iff,D.row_iff,D.row_iff]
  exact exists_congr fun b ↦ and_congr (same.update _ _) (by rw [count_eq same j b])

theorem preserved (same : Follows t y) (i : Slot q) (f : Addr m q → Bool) :
    (policy i f).atLog t = (policy i f).atLog y := by
  have eq : OperationTrace.Same t y := ⟨same.dag.symm,Phase.events same.edits⟩
  rw [policy,atLog,atLog,chart_eq eq]
  rfl

def first (i : Slot q) : Reader (constant (through m i)) :=
  ⟨fun _ ↦ ⟨(through m i).row,q+1⟩,fun _ ↦ rfl⟩

noncomputable def read (i : Slot q) (f : Addr m q → Bool) : Reader (policy i f) :=
  reader (first i) (chart q (deny f)).reader

def bill (m q : Nat) := fee m q (q+1) (Chart.fee m q)

theorem bound (i : Slot q) (f : Addr m q → Bool) : (read i f).Within (bill m q) :=
  steps (f := first i) (u := q+1) (fun _ _ _ ↦ le_rfl) (chart q (deny f)).steps

theorem bill_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ bill (m z) (q z)) :=
  fee_poly pm pq (pq.add (PolyBound.const 1)) (Chart.fee_poly pm pq)

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
