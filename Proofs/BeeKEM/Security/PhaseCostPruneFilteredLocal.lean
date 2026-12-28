module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredRisk
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredFair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Local

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Common.Pins (positions positions_length touched positions_subset)
open Peel.Product

section One

variable {m q k W r : Nat} {v : Trace m} {F : Feature m q W}

def relevant : Query (User m) → Bool
  | .create .. | .add .. | .update .. | .compromise .. => true
  | _ => false

def count (v : Trace m) := v.log.countP relevant

def width (q k : Nat) (v : Trace m) := (positions q (Common.all m) k v).card

theorem entry_count (q : Nat) (qs : List (Query (User m))) :
    (qs.filterMap (Common.Pins.entry q)).length ≤ qs.countP relevant := by
  induction qs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.countP_cons]
    by_cases h : relevant x = true
    · rw [ite_eq_left h]
      cases Common.Pins.entry q x <;> simp only [List.length_cons] <;> omega
    rw [ite_eq_right h]
    have empty : Common.Pins.entry q x = none := by cases x <;> first | rfl | contradiction
    rw [empty]
    exact ih

theorem by_touched (yes : possible q k v = true) :
    width q k v ≤ (touched q v.log).card :=
  Finset.card_le_card (positions_subset yes)

theorem by_count (yes : possible q k v = true) : width q k v ≤ count v :=
  (by_touched yes).trans ((List.toFinset_card_le _).trans (entry_count q v.log))

theorem by_length (yes : possible q k v = true) :
    width q k v + challengeCount v.log ≤ v.log.length := positions_length yes

theorem pins (yes : possible q k v = true) :
    (Fraction.pins (Rows.table m q) (Joint.limits F k v)).card ≤ width q k v :=
  (Finset.card_le_card (Fair.subset yes)).trans Finset.card_image_le

theorem dense (yes : possible q k v = true) (limit : width q k v ≤ r) :
    Dense (fair (Rows.width m q)) (Rows.table m q) (Joint.limits F k v) (2^r) := by
  let D := Rows.table m q
  let L := Joint.limits F k v
  have bound : (Fraction.pins D L).card ≤ r := (pins yes).trans limit
  refine (dense_product _ _ _ (by positivity)).mpr
    ⟨Rows.separated ((Joint.sound_iff v).mpr (Common.clear_iff.mp yes)),?_⟩
  have uniform (i : Fin (Rows.width m q)) (b) : ratio (fair (Rows.width m q)) i b = 1/2 := by
    norm_num [ratio,Peel.Product.total,fair]
  simp only [uniform,Finset.prod_const,div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) bound)

end One

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (s : Nat → Nat)

def condition (m q s : Nat → Nat) : Risk.Condition m := fun z k v ↦ width (q z) k v ≤ s z

def Scope : Prop := Risk.Scope J hh K e f A (condition m q s)
def Rare : Prop := Risk.Rare J hh K e S f A (condition m q s)

def Counted : Prop := Risk.Rare J hh K e S f A (fun z _ v ↦ count v ≤ s z)

def Touched : Prop :=
  Risk.Rare J hh K e S f A (fun z _ v ↦ (touched (q z) v.log).card ≤ s z)

variable {J hh K e S f A s}

theorem Counted.rare (ok : Counted J hh K e S f A s) : Rare J hh K e S f A s :=
  Risk.Rare.mono ok (fun _ _ _ _ _ yes h ↦ (by_count yes).trans h)

theorem Touched.rare (ok : Touched J hh K e S f A s) : Rare J hh K e S f A s :=
  Risk.Rare.mono ok (fun _ _ _ _ _ yes h ↦ (by_touched yes).trans h)

theorem Scope.rare (ok : Scope J hh K e f A s) : Rare J hh K e S f A s :=
  Risk.Scope.rare ok

theorem rare_of_length
    (ok : Risk.Rare J hh K e S f A (fun z _ v ↦ v.log.length ≤ s z + challengeCount v.log)) :
    Rare J hh K e S f A s :=
  ok.mono fun _ _ _ _ _ yes h ↦ Nat.le_of_add_le_add_right ((by_length yes).trans h)

theorem handles (bits m q N s : Nat → Nat) :
    Risk.Handles q (condition m q s) (Rows.fields bits m q N) (Fair.actions bits m q N)
      (fun z ↦ 2^s z) :=
  fun _ _ _ _ _ ↦ dense_good _ _ fun _ mem ↦ dense mem.1 mem.2

variable (bits N s) (pm : PolyBound m) (pq : PolyBound q)
    (power : PolyBound (fun z ↦ 2^s z))

def base : FixedCoins.Algorithms Unit bits m q N :=
  Weighted.base (Fair.catalog bits m q N) (Fair.fast bits N pm pq)
    (fun _ ↦ by positivity) pm pq power (PolyBound.const 1)

def directory : FixedCoins.Algorithms Unit bits m q N :=
  Filtered.Meter.wrap pm pq (base bits N s pm pq power)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (i : Unit) (d : Nat) :
    SameTraining ((directory bits N s pm pq power) i d).plan J P h :=
  Weighted.sameTraining (Fair.catalog bits m q N) (Fair.fast bits N pm pq)
    (fun _ ↦ by positivity) pm pq power (PolyBound.const 1) i d

theorem of_rare (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Rare J hh K e S f A s) : Adequate (base bits N s pm pq power) J hh K e S f A :=
  Risk.Handles.adequate (Peel.Product.Meter.software (Fair.catalog bits m q N))
    (fun _ ↦ by positivity) pm pq power (PolyBound.const 1)
    (Peel.Product.Meter.fast _ (Fair.fast bits N pm pq) pm pq) lim (handles bits m q N s) ok

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (ok : Scope J hh K e f A s) :
    Adequate (base bits N s pm pq power) J hh K e S f A :=
  of_rare bits N s pm pq power lim ok.rare

theorem of_counted (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Counted J hh K e S f A s) : Adequate (base bits N s pm pq power) J hh K e S f A :=
  of_rare bits N s pm pq power lim ok.rare

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Local
