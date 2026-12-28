module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelChecks

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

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

variable {bits m q w r B : Nat → Nat} {Y : Nat → Pairs bits m q w}

theorem portion_two {n p : Nat} (E : Fin n × Fin p → Bool) :
    Tally.portion E = mean (fun i ↦ Tally.portion (fun j ↦ E (i,j))) := by
  rw [Risk.portion_two]
  simp only [Tally.portion,Fintype.card_fin]
  rfl

abbrev Both (r bits m q w B : Nat → Nat) (d z : Nat) :=
  Fin (Private.count r z) × Tickets bits m q w B d z

noncomputable def joint (r B : Nat → Nat) (d : Nat) (Y : Nat → Pairs bits m q w)
    (z k : Nat) (a : Both r bits m q w B d z) : Bool :=
  reject B d (Y a.1.val) z k a.2

def Averaged (r m q : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∃ B, PolyBound B ∧ ∀ d, Risk.SmallCount q (joint r B d Y)

theorem pos_pair (r bits q : Nat → Nat) (pw : ∀ z, 0 < w z) (z : Nat) :
    0 < Fintype.card (Fin (Private.count r z) × Fin (widthOf bits q w z)) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_pos (Private.positive r z) (Ordinary.positive bits q pw z)

theorem pos_both (r bits m q B : Nat → Nat) (pw : ∀ z, 0 < w z) (d z : Nat) :
    0 < Fintype.card (Both r bits m q w B d z) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_pos (Private.positive r z) (positive bits q m B pw d z)

theorem combined {u x y : Nat} {E : Fin u × Fin x → Bool} {G : Fin u × Fin y → Bool}
    {a b : ℝ} (pos : 0 < u)
    (le : ∀ j : Fin u, Tally.portion (fun i ↦ E (j,i)) ≤
      Tally.portion (fun i ↦ G (j,i)) + a + b) :
    Tally.portion E ≤ Tally.portion G + a + b := by
  rw [portion_two,portion_two]
  have h := Common.Sample.mean_le le
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const pos,mean_const pos] at h
  exact h

theorem combined_scale {u x y : Nat} {E : Fin u × Fin x → Bool} {G : Fin u × Fin y → Bool}
    {a : ℝ} (le : ∀ j : Fin u, Tally.portion (fun i ↦ E (j,i)) ≤
      a * Tally.portion (fun i ↦ G (j,i))) :
    Tally.portion E ≤ a * Tally.portion G := by
  rw [portion_two,portion_two,← mean_scale]
  exact Common.Sample.mean_le le

theorem recover (pw : ∀ z, 0 < w z) :
    Averaged r m q Y → Mixed r m q Y := by
    rintro ⟨B,pB,small⟩
    have p := pB.add (PolyBound.const 1)
    refine ⟨_,fun j ↦ prune B (Y j),p.add p,?_,fun z k _ _ j ↦ prune_good B (Y j.val) z k⟩
    refine approximate (pos_pair r bits q pw) (pos_both r bits m q B pw) small ?_
    intro d z k _ _
    apply combined (Private.positive r z)
    intro j
    exact deletion_le (width_pos bits q pw z) (scale_pos d z) (q z) k (B z) (z+1)
      (logs (Y j.val) z k)

theorem check_rate (Y : Pairs bits m q w) (pw : ∀ z, 0 < w z)
    (z k d : Nat) (E : Flags bits q w)
    (ok : Clear (q z) k (Ideal.pool (Y z k) (E z k)) ∧
      sparse (observation (m z) (q z)) k (Ideal.pool (Y z k) (E z k)) (B z)) :
    Tally.portion (reject B d Y z k) ≤ draws m q B d z * Tally.portion (E z k) :=
  bad_le (width_pos bits q pw z) (draws m q B d z) ok.1 ok.2

theorem tested (pm : PolyBound m) (pq : PolyBound q) (pw : ∀ z, 0 < w z) :
    Mixed r m q Y → Averaged r m q Y := by
  rintro ⟨B,E,pB,small,ok⟩
  refine ⟨B,pB,fun d ↦ scaled (pos_pair r bits q pw) (pos_both r bits m q B pw d)
    (draws_poly pm pq pB d) small ?_⟩
  intro z k hk up
  apply combined_scale
  intro j
  simp only [joint,marked]
  exact check_rate (Y j.val) pw z k d (E j.val) (ok z k hk up j)

theorem averaged_iff (pm : PolyBound m) (pq : PolyBound q) (pw : ∀ z, 0 < w z) :
    Averaged r m q Y ↔ Mixed r m q Y := ⟨recover pw,tested pm pq pw⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
