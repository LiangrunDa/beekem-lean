module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredBlendMeter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Blend

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Peel.Product (compatible action tests fair)

section One

variable {m q k W : Nat} {F : Feature m q W} {xs : Set (Trace m)}

def fits (q k s r : Nat) (v : Trace m) :=
  Local.width q k v ≤ s ∨ Changes.distance q k v ≤ r

def factor (m q s r : Nat) := 2^s + Peel.Product.Sparse.factor (Peel.Product.Rows.width m q) r

def unbiased (F : Feature m q W) (k : Nat) :=
  action (fair (Peel.Product.Rows.width m q)) (tests (Peel.Product.Rows.table m q) F k)

def biased (F : Feature m q W) (k : Nat) :=
  action (Peel.Product.Sparse.bias (Peel.Product.Rows.width m q)) (tests (Changes.table m q) F k)

theorem left (s : Nat) (yes : ∀ v ∈ xs, possible q k v = true) :
    Candidate F k (2^s) xs (fun v ↦ Local.width q k v ≤ s) (unbiased F k) :=
  of_product _ (compatible _ (fun v mem ↦ Peel.Product.Rows.separated
    ((Joint.sound_iff v).mpr (Common.clear_iff.mp (yes v mem)))))
    (fun v mem few ↦ (Local.dense (yes v mem) few).2)

theorem right (r : Nat) (yes : ∀ v ∈ xs, possible q k v = true) :
    Candidate F k (Peel.Product.Sparse.factor (Peel.Product.Rows.width m q) r)
      xs (fun v ↦ Changes.distance q k v ≤ r) (biased F k) :=
  of_product _ (compatible _ (fun v mem ↦ Changes.separated
    ((Joint.sound_iff v).mpr (Common.clear_iff.mp (yes v mem)))))
    (fun v mem few ↦ (Changes.dense (yes v mem) few).2)

theorem progress (s r : Nat) (yes : ∀ v ∈ xs, possible q k v = true)
    (all : ∀ v ∈ xs, fits q k s r v) :
    Peel.Good F k (factor m q s r) xs (mix (unbiased F k) (biased F k)) :=
  good (left s yes) (right r yes) all

theorem by_counts {v : Trace m} {s r : Nat} (pass : possible q k v = true)
    (few : Local.count v ≤ s ∨ (Changes.exposed v).card + (Changes.issued v).card ≤ r) :
    fits q k s r v :=
  few.imp ((Local.by_count pass).trans ·) ((Changes.distance_le ..).trans ·)

end One

def rates (m q s : Nat → Nat) (r : Nat) := fun z ↦ factor (m z) (q z) (s z) r

theorem positive (m q s : Nat → Nat) (r z : Nat) : 0 < rates m q s r z :=
  Nat.add_pos_left (pow_pos (by decide) _) _

theorem rates_poly {m q s : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (power : PolyBound (fun z ↦ 2^s z)) (r : Nat) : PolyBound (rates m q s r) :=
  power.add (Peel.Product.Sparse.factor_poly (Peel.Product.Rows.width_poly pm pq) r)

def condition (m q s : Nat → Nat) (r : Nat) : Risk.Condition m :=
  fun z k ↦ fits (q z) k (s z) r

def actions (bits m q N : Nat → Nat) :=
  Meter.actions (Fair.actions bits m q N)
    (Peel.Product.actions (Peel.Product.Rows.fields bits m q N) (Changes.tables bits m q N)
      (Peel.Product.Mixed.distributions (Changes.choices bits m q N)))

def software (bits m q N : Nat → Nat) :
    Peel.Meter.Software (Peel.Product.Rows.fields bits m q N) (actions bits m q N) :=
  Meter.software (Peel.Product.Meter.software (Fair.catalog bits m q N))
    (Peel.Product.Meter.software (Peel.Product.Mixed.catalog (Changes.software bits m q N)))

theorem fast (bits N : Nat → Nat) {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    Peel.Meter.Fast (software bits m q N) :=
  Meter.fast (Peel.Product.Meter.fast _ (Fair.fast bits N pm pq) pm pq)
    (Peel.Product.Meter.fast _ (Peel.Product.Mixed.fast (Peel.Product.Rows.width_poly pm pq)
      (Changes.ready ..)) pm pq)

theorem handles (bits m q N s : Nat → Nat) (r : Nat) :
    Risk.Handles q (condition m q s r) (Peel.Product.Rows.fields bits m q N)
      (actions bits m q N) (rates m q s r) :=
  fun z _ _ _ _ ↦ progress (s z) r (fun _ mem ↦ mem.1) (fun _ mem ↦ mem.2)

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (s : Nat → Nat) (r : Nat)

def Scope : Prop := Risk.Scope J hh K e f A (condition m q s r)
def Rare : Prop := Risk.Rare J hh K e S f A (condition m q s r)
def Counted : Prop :=
  Risk.Rare J hh K e S f A (fun z _ v ↦
    Local.count v ≤ s z ∨ (Changes.exposed v).card + (Changes.issued v).card ≤ r)

variable {J hh K e S f A s r}

theorem Counted.rare (ok : Counted J hh K e S f A s r) : Rare J hh K e S f A s r :=
  Risk.Rare.mono ok (fun _ _ _ _ _ yes h ↦ by_counts yes h)

theorem Scope.rare (ok : Scope J hh K e f A s r) : Rare J hh K e S f A s r :=
  Risk.Scope.rare ok

theorem of_local (ok : Local.Rare J hh K e S f A s) :
    Rare J hh K e S f A s r :=
  Risk.Rare.mono ok (fun _ _ _ _ _ _ h ↦ Or.inl h)

theorem of_changes (ok : UniformSmall (magnitude
    (Cap.amount q (Changes.misses J hh K e S f A r)))) :
    Rare J hh K e S f A s r :=
  Risk.Rare.mono (E := fun z k v ↦ Changes.distance (q z) k v ≤ r) ok
    (fun _ _ _ _ _ _ h ↦ Or.inr h)

variable (bits N s) (pm : PolyBound m) (pq : PolyBound q)
    (power : PolyBound (fun z ↦ 2^s z))

def base : FixedCoins.Algorithms Nat bits m q N :=
  fun r ↦ Rounds.base (software bits m q N) (positive m q s r)
    pm pq (rates_poly pm pq power r) (PolyBound.const 1) (fast bits N pm pq) ()

def directory : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Meter.wrap pm pq (base bits N s pm pq power)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (r d : Nat) :
    SameTraining ((directory bits N s pm pq power) r d).plan J P h :=
  Rounds.sameTraining (software bits m q N) (positive m q s r)
    pm pq (rates_poly pm pq power r) (PolyBound.const 1) (fast bits N pm pq) () d

theorem of_rare (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Rare J hh K e S f A s r) : Adequate (base bits N s pm pq power) J hh K e S f A := by
  intro d
  obtain ⟨_,err,small,learn⟩ := Risk.Handles.adequate (software bits m q N) (positive m q s r)
    pm pq (rates_poly pm pq power r) (PolyBound.const 1) (fast bits N pm pq)
    lim (handles bits m q N s r) ok d
  exact ⟨r,err,small,learn⟩

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Scope J hh K e f A s r) : Adequate (base bits N s pm pq power) J hh K e S f A :=
  of_rare bits N s pm pq power lim ok.rare

theorem of_counted (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Counted J hh K e S f A s r) : Adequate (base bits N s pm pq power) J hh K e S f A :=
  of_rare bits N s pm pq power lim ok.rare

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Blend
