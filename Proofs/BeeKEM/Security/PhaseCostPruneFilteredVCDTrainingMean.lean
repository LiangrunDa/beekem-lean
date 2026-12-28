module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingMain
public import Proofs.BeeKEM.Security.PhasePrivateTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training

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

open Randomize (avg)

variable {bits m q w r B : Nat → Nat} {Y : Nat → Pairs bits m q w}

def marked (r : Nat → Nat) (E : Nat → Flags bits q w) (z k : Nat)
    (a : Fin (Private.count r z) × Fin (widthOf bits q w z)) : Bool :=
  E a.1.val z k a.2

noncomputable def penalty (E : Nat → Flags bits q w) (j : Nat) : Amount :=
  Cap.amount q (fun z k ↦ Tally.portion (E j z k))

theorem marked_iff (r : Nat → Nat) (pw : ∀ z, 0 < w z) (E : Nat → Flags bits q w) :
    Risk.SmallCount q (marked r E) ↔
      UniformSmall (magnitude (avg (Private.count r) (penalty E))) := by
  have pos (z) : 0 < Fintype.card (Fin (Private.count r z) × Fin (widthOf bits q w z)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos (Private.positive r z) (Ordinary.positive bits q pw z)
  rw [← Risk.count_iff _ pos]
  have eq : Cap.amount q (fun z k ↦ Tally.portion (marked r E z k)) =
      avg (Private.count r) (penalty E) := by
    funext z k
    rw [Cap.amount,Risk.portion_two]
    apply congrArg mean
    funext i
    rw [penalty,Cap.amount,Tally.portion,Fintype.card_fin]
    rfl
  rw [eq]

def Mixed (r m q : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∃ B, ∃ E : Nat → Flags bits q w, PolyBound B ∧ Risk.SmallCount q (marked r E) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ j : Fin (Private.count r z),
      let xs := Ideal.pool (Y j.val z k) (E j.val z k)
      Clear (q z) k xs ∧ sparse (observation (m z) (q z)) k xs (B z)

theorem Mixed.train (ok : Mixed r m q Y) :
    ∃ i, ∃ E : Nat → Flags bits q w, Risk.SmallCount q (marked r E) ∧
      ∀ j d, Trains (plans m q i d) (Y j) (E j) d := by
  obtain ⟨B,E,pB,rare,good⟩ := ok
  obtain ⟨i,up⟩ := VCD.dominates (pB.add (PolyBound.const 1))
  let X : Nat → Flags bits q w := fun j z k a ↦
    if j < Private.count r z then E j z k a else true
  have eq : marked r X = marked r E := by
    funext z k a
    simp only [marked,X,a.1.isLt,↓reduceIte]
  refine ⟨i,X,eq.symm ▸ rare,?_⟩
  intro j d z k hk le f yes
  have valid : j < Private.count r z := by
    by_contra no
    have h := yes ⟨0,trials_pos m q (count m q i d) (fun _ ↦ 1) d z⟩
    simp [X,no] at h
  obtain ⟨allowed,narrow⟩ := good z k hk le ⟨j,valid⟩
  have ready := ((to_profiles narrow allowed).mono (up z)).good
  have enough : trials m q (count m q i d) (fun _ ↦ 1) d z <
      2 ^ Peel.passes m q (rates i) (fun _ ↦ 1) d z :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
      (Peel.enough m q (rates i) (fun _ ↦ 1) d z)
  have hit (u) : E j z k (f u) = false := by simpa only [X,valid,↓reduceIte] using yes u
  exact ready.proper (Y := logs (Y j) z k ∘ f)
    (fun u ↦ Or.inl ⟨f u,hit u,rfl⟩) (VCD.positive i z) enough
    (Peel.positive m q (fun _ ↦ 1) (VCD.positive i) d z)

variable {P : Nat → Suite} {W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Nat → Derived.Actors P bits m q} {X : Drawers P m q h w}
    (J : Cuts q (fun _ ↦ 1)) (lim : ∀ j z u, Game.QueryBound (A j z u) (q z+1))
    (pw : ∀ z, 0 < w z) (src : HeldOut.Exact X S)
    (pm : PolyBound m) (pq : PolyBound q)

include lim src pm pq

theorem accuracy {C : Choices m q B W} {E : Nat → Flags bits q w} {d : Nat}
    (done : ∀ j, Trains C (runs hh K e f (A j) X) (E j) d)
    (pB : PolyBound B) (pW : PolyBound W)
    (rare : UniformSmall (magnitude (avg (Private.count r) (penalty E)))) :
    Accuracy d (magnitude (avg (Private.count r) (fun j ↦
      loss J hh K e S f (A j) X C pw d))) := by
  have fee := (rare.mul_poly (trials_poly pm pq pB pW d)).accuracy (d+2)
  refine ((fee.add (BatchFit.tail.accuracy _)).add (inverse d)).mono ?_
  intro z k hk
  have nn : 0 ≤ avg (Private.count r) (fun j ↦ loss J hh K e S f (A j) X C pw d) z k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)
      (Nat.cast_nonneg _)
  rw [magnitude,abs_of_nonneg nn]
  have mean_le := Common.Sample.mean_le (fun j : Fin (Private.count r z) ↦
    (done j.val).bound J pw (lim j.val) src z k hk)
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (Private.positive r z),
    mean_const (Private.positive r z),mean_scale] at mean_le
  refine (ENNReal.ofReal_le_ofReal mean_le).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  rw [magnitude,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_abs_self _) (Nat.cast_nonneg _))

theorem Mixed.accuracy (ok : Mixed r m q (fun j ↦ runs hh K e f (A j) X)) :
    ∃ i, ∀ d, Accuracy d (magnitude (avg (Private.count r) (fun j ↦
      loss J hh K e S f (A j) X (plans m q i d) pw d))) := by
  obtain ⟨i,E,rare,trained⟩ := ok.train
  exact ⟨i,fun d ↦ Training.accuracy J lim pw src pm pq (fun j ↦ trained j d)
    (count_poly pm pq i d) (PolyBound.const 1) ((marked_iff r pw E).mp rare)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training
