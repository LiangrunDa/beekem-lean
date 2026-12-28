module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDProjection

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Neighborhood (Coord)
open Pack.Block (ideal)

section Active

variable {m q k B W N : Nat} {F : Feature m q W} {xs : Set (Trace m)}
    {R R' : Word m q → Word m q → Prop} {J : Partition (q+1) N}

def separate (x y : Word m q) := ∀ c, y c = true → x c = false

theorem separate_iff {v : Trace m} :
    separate (side F k false v) (side F k true v) ↔ possible q k v = true := by
  rw [possible,Common.clear_iff]
  refine Iff.trans ?_ (Joint.sound_iff (F := F) (k := k) v)
  simp only [separate,side,Bool.false_eq_true,↓reduceIte,Bool.not_eq_false',
    Pack.Labeling.Limits.Sound]

def active (J : Partition (q+1) N) (k : Nat) (xs : Set (Trace m))
    (x y : Word m q) := connection J k xs x y ∧ separate x y

def joint (R : Word m q → Word m q → Prop) (c : Coord m q) : Prop :=
  (∃ x y, R x y ∧ x c = true) ∧ (∃ x y, R x y ∧ y c = true)

def Narrow (R : Word m q → Word m q → Prop) (B : Nat) :=
  Thin (project (joint R) R) B

theorem Narrow.mono (ok : Narrow R B) (sub : ∀ x y, R' x y → R x y) : Narrow R' B := by
  refine Thin.fewer ok sub ?_
  rintro c ⟨⟨x,y,h,left⟩,a,b,g,right⟩
  exact ⟨⟨x,y,sub _ _ h,left⟩,a,b,sub _ _ g,right⟩

theorem Width.narrow (ok : Width J k xs B) : Narrow (active J k xs) B :=
  (ok.thin.subset (fun _ _ h ↦ h.1)).shrink _

def selected (F : Feature m q W) (k : Nat) (R : Word m q → Word m q → Prop) : Set (Trace m) :=
  {v | R (side F k false v) (side F k true v)}

theorem projected (ok : Narrow R B) :
    sparse F k (selected F k R) B := by
  refine Thin.fewer ok ?_ ?_
  · rintro _ _ ⟨v,mem,rfl,rfl⟩
    exact mem
  rintro c ⟨x,a,y,b,h⟩
  simp only [clash,Bool.and_eq_true] at h
  exact ⟨⟨_,_,a,h.2⟩,_,_,b,h.1.1⟩

theorem clear (F : Feature m q W) (k : Nat) (J : Partition (q+1) N) (xs : Set (Trace m)) :
    Clear q k (selected F k (active J k xs)) :=
  fun _ mem ↦ (separate_iff (F := F)).mp mem.2

end Active

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Usable : Prop :=
  ∃ B err, PolyBound B ∧ UniformSmall (magnitude err) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ outside,
      (draws (S z) (m z) (q z) (h z)).real outside ≤ err z k ∧
      Narrow (active (J z) k (traces hh K e f A z k outside)) (B z)

variable {J hh K e S f A}

theorem Manageable.usable (h : Manageable J hh K e S f A) : Usable J hh K e S f A := by
  obtain ⟨B,err,p,rare,all⟩ := h
  refine ⟨B,err,p,rare,?_⟩
  intro z k lo up
  obtain ⟨E,rate,n⟩ := all z k lo up
  exact ⟨E,rate,n.narrow⟩

variable {z k : Nat}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in

theorem transfer {w : Nat} (F : Feature (m z) (q z) w) (d : Seeds bits q N z)
    {E : Set (Draw (P z) (m z) (q z) (h z))}
    {x : Draw (P z) (m z) (q z) (h z)} (free : x ∉ E) (y : Nat → Bits (bits z)) :
    Eligible (q z) k (selected F k (active (J z) k (traces hh K e f A z k E)))
      (Joint.outputs J hh K e f A z k d (x,y)) := by
  intro b win yes
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  obtain ⟨a,capt⟩ := witnessed (D := D) (k := k) (f := f z) (A := A z) (J z) d x y b
  let i := (ticket (bits z) (N z) (q z+1) d).1
  refine ⟨?_,separate_iff.mpr yes⟩
  refine ⟨ideal k D (f z) (A z) (x,a),⟨capt.score.mp win,x,free,a,rfl⟩,i,?_,?_⟩
  · rw [wallet_eq]
    exact (same_wallet capt).symm
  exact (same_demand capt).symm

theorem Usable.effective (F : Fields bits m q N W) (ok : Usable J hh K e S f A) :
    Effective J hh K e S f A F := by
  obtain ⟨B,err,poly,rare,all⟩ := ok
  refine ⟨B,err,poly,rare,?_⟩
  intro z k lo up
  obtain ⟨E,small,bound⟩ := all z k lo up
  refine ⟨fun _ ↦ err z k,fun u ↦ ?_,(mean_const ((J z).nonempty (bits z)) _).le⟩
  refine ⟨_,⟨clear _ _ _ _,projected bound⟩,le_trans ?_ small⟩
  let μ := draws (S z) (m z) (q z) (h z)
  have fst : MeasurePreserving Prod.fst (law μ (uniform (bits z))) μ := measurePreserving_fst
  have upper : (law μ (uniform (bits z))).real (Prod.fst ⁻¹' toMeasurable μ E) = μ.real E := by
    rw [fst.measureReal_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measureReal_def,measure_toMeasurable,measureReal_def]
  refine le_trans (measureReal_mono ?_) upper.le
  rintro ⟨x,y⟩ miss
  apply subset_toMeasurable μ E
  by_contra free
  exact miss (transfer _ u free y)

variable (bits N)

theorem Usable.adequate (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (test : Usable J hh K e S f A) :
    Adequate (base bits N pm pq) J hh K e S f A :=
  Effective.adequate (reader bits N) pm pq (PolyBound.const 1) (fast bits N m q) lim
    (test.effective _)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
