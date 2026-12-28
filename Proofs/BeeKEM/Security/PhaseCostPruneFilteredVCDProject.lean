module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCD

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD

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
open Peel (Active On)

variable {m q k W B n d : Nat} {F : Feature m q W} {xs : Set (Trace m)}
    {Y : Fin n → Trace m} {a : Active n}

def relevant (F : Feature m q W) (k : Nat) (xs : Set (Trace m)) (c : Coord m q) : Prop :=
  ∃ x ∈ xs, ∃ y ∈ xs, clash F k x y c = true

def hot (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) (a : Active n)
    (c : Coord m q) : Bool :=
  (List.finRange n).any fun i ↦ (List.finRange n).any fun j ↦
    a i && a j && clash F k (Y i) (Y j) c

theorem hot_iff {c : Coord m q} :
    hot F k Y a c = true ↔
      ∃ i j, a i = true ∧ a j = true ∧ clash F k (Y i) (Y j) c = true := by
  simp only [hot,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,and_assoc]

theorem hot_relevant (on : On xs Y a) (c : Coord m q) (h : hot F k Y a c = true) :
    relevant F k xs c := by
  obtain ⟨i,j,hi,hj,eq⟩ := hot_iff.mp h
  exact ⟨Y i,on i hi,Y j,on j hj,eq⟩

def side (F : Feature m q W) (k : Nat) (b : Bool) (x : Trace m) (c : Coord m q) :=
  let l := Joint.limits F k x
  if b then l.low c else !l.high c

def key (F : Feature m q W) (k : Nat) (b : Bool) (Y : Fin n → Trace m)
    (a : Active n) (i : Fin n) :=
  signature (hot F k Y a) (side F k b) (Y i)

def select (F : Feature m q W) (k : Nat) (b : Bool) : Peel.Action m :=
  fun n Y a ↦ best a (key F k b Y a) (List.finRange n)

def action (F : Feature m q W) (k : Nat) :=
  Blend.mix (select F k true) (select F k false)

def Clear (q k : Nat) (xs : Set (Trace m)) := ∀ v ∈ xs, possible q k v = true

theorem Clear.low {x : Trace m} (yes : Clear q k xs) (mem : x ∈ xs) :
    (Joint.limits F k x).Sound :=
  (Joint.sound_iff x).mpr (Common.clear_iff.mp (yes x mem))

theorem key_ne (yes : Clear q k xs) (on : On xs Y a) {i j : Fin n}
    (hi : a i = true) (hj : a j = true) {c : Coord m q}
    (hit : clash F k (Y i) (Y j) c = true) (b : Bool) :
    key F k b Y a i ≠ key F k b Y a j := by
  have mark : hot F k Y a c = true := hot_iff.mpr ⟨i,j,hi,hj,hit⟩
  have left := yes.low (F := F) (on i hi) c
  have right := yes.low (F := F) (on j hj) c
  simp only [clash,Bool.and_eq_true,Bool.not_eq_true'] at hit
  intro eq
  have h : c ∈ key F k b Y a i ↔ c ∈ key F k b Y a j := by rw [eq]
  simp only [key,signature,Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true,
    mark,side] at h
  cases b
  · simp [hit.2,right hit.1.1] at h
  simp only [↓reduceIte,hit.1.1,iff_true] at h
  exact Bool.noConfusion ((left h).symm.trans hit.2)

theorem matching (yes : Clear q k xs) (on : On xs Y a) {i j : Fin n} {b : Bool}
    (hi : a i = true) (hj : a j = true) (eq : key F k b Y a i = key F k b Y a j) :
    edge F k (Y i) (Y j) = false := by
  apply Bool.eq_false_iff.mpr
  intro conflict
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp conflict
  rcases (Bool.or_eq_true ..).mp test with l|r
  · exact key_ne yes on hi hj l b eq
  exact key_ne yes on hj hi r b eq.symm

theorem candidate (b : Bool) {R : Trace m → Prop} (yes : Clear q k xs)
    (ok : Growth (relevant F k xs) (side F k b) {v | v ∈ xs ∧ R v} B) :
    Blend.Candidate F k B xs R (select F k b) := by
  constructor
  · intro n Y a x on sub
    apply follows (g := key F k b Y a) (fun i hi ↦ (sub i hi).1)
    apply Growth.card (Y := Y) ok (hot_relevant on)
    intro i hi
    obtain ⟨mem,r⟩ := sub i (Finset.mem_filter.mp hi).2
    exact ⟨on i mem,r⟩
  intro n Y a on i j hi hj
  obtain ⟨ai,li⟩ := (Bool.and_eq_true ..).mp hi
  obtain ⟨aj,lj⟩ := (Bool.and_eq_true ..).mp hj
  exact matching yes on ai aj (alike a (key F k b Y a) _ li lj)

def Cover (F : Feature m q W) (k B : Nat) (xs : Set (Trace m)) : Prop :=
  Clear q k xs ∧ ∃ R : Bool → Trace m → Prop,
    (∀ v ∈ xs, R true v ∨ R false v) ∧
    ∀ b, Growth (relevant F k xs) (side F k b) {v | v ∈ xs ∧ R b v} B

def Limited (F : Feature m q W) (k d : Nat) (xs : Set (Trace m)) : Prop :=
  Clear q k xs ∧ ∃ R : Bool → Trace m → Prop,
    (∀ v ∈ xs, R true v ∨ R false v) ∧
    ∀ b, Dimension (relevant F k xs) (side F k b) {v | v ∈ xs ∧ R b v} d

theorem Limited.cover (ok : Limited F k d xs) : Cover F k (bound (m+1+(q+1)) d) xs := by
  obtain ⟨yes,R,split,h⟩ := ok
  refine ⟨yes,R,split,fun b ↦ ?_⟩
  have card : Fintype.card (Coord m q) = m+1+(q+1) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  rw [← card]
  exact (h b).growth

theorem Cover.good (ok : Cover F k B xs) :
    Peel.Good F k (B+B) xs (action F k) := by
  obtain ⟨yes,R,split,h⟩ := ok
  exact Blend.good (candidate true yes (h true)) (candidate false yes (h false)) split

theorem from_dimension (yes : Clear q k xs) (b : Bool)
    (ok : Dimension (relevant F k xs) (side F k b) xs d) : Limited F k d xs := by
  refine ⟨yes,fun c _ ↦ c = b,fun _ _ ↦ by cases b <;> simp,?_⟩
  intro a S independent
  obtain ⟨_,⟨_,eq⟩,_⟩ := independent.2 ∅ (Finset.empty_subset _)
  subst a
  refine ok _ ⟨independent.1,?_⟩
  intro u sub
  obtain ⟨x,h,v⟩ := independent.2 u sub
  exact ⟨x,h.1,v⟩

def Columns (F : Feature m q W) (k : Nat) (xs : Set (Trace m)) (b : Bool) (d : Nat) : Prop :=
  ∃ col : Coord m q → Fin d, ∀ i j, relevant F k xs i → relevant F k xs j →
    col i = col j →
      (∀ x ∈ xs, side F k b x i = true → side F k b x j = true) ∨
      (∀ x ∈ xs, side F k b x j = true → side F k b x i = true)

theorem Columns.dimension {b : Bool} (ok : Columns F k xs b d) :
    Dimension (relevant F k xs) (side F k b) xs d := by
  obtain ⟨col,ord⟩ := ok
  intro S indep
  have imp {i j : Coord m q} (hi : i ∈ S) (hj : j ∈ S)
      (step : ∀ x ∈ xs, side F k b x i = true → side F k b x j = true) : i = j := by
    obtain ⟨x,hx,eq⟩ := indep.2 {i} (Finset.singleton_subset_iff.mpr hi)
    exact (Finset.mem_singleton.mp ((eq j hj).mp
      (step x hx ((eq i hi).mpr (Finset.mem_singleton_self i))))).symm
  have injective : Set.InjOn col S := by
    intro i hi j hj eq
    rcases ord i j (indep.1 i hi) (indep.1 j hj) eq with f|f
    · exact imp hi hj f
    exact (imp hj hi f).symm
  rw [← Finset.card_image_of_injOn injective]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Columns.limited {b : Bool} (ok : Columns F k xs b d) (yes : Clear q k xs) :
    Limited F k d xs :=
  from_dimension yes b ok.dimension

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD
