module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDOrigin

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

open Pack.Block (ideal)

abbrev Rule (m q : Nat → Nat) := ∀ z, Catalog (m z) (q z) → Prop

def few (m q B : Nat → Nat) : Rule m q := fun z T ↦ Small T (B z)

def low (m q : Nat → Nat) (d : Nat) : Rule m q := fun _ T ↦ Low T d

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (R : Rule m q)

def ok (z k : Nat) (T : Catalog (m z) (q z))
    (x : Draw (P z) (m z) (q z) (h z)) : Prop :=
  ∀ y, let t := ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (x,y)
       Game.Accept k true t → Covered (J z) k T t

def Full : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ T, R z T ∧ ∀ x, ok J hh K e f A z k T x

def Supported (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ T, R z T ∧
    (draws (S z) (m z) (q z) (h z)).real {x | ¬ ok J hh K e f A z k T x} ≤ err z k

variable {J hh K e S f A R} {err : Amount} {z k d : Nat}
    {T : Catalog (m z) (q z)} {F : Fields bits m q N W}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in

theorem ok.holds {x : Draw (P z) (m z) (q z) (h z)} (good : ok J hh K e f A z k T x)
    {w : Nat} (G : Feature (m z) (q z) w) (u : Seeds bits q N z) (y : Nat → Bits (bits z)) :
    Eligible (q z) k (admits G k T) (Joint.outputs J hh K e f A z k u (x,y)) := by
  intro b win yes
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  obtain ⟨a,capt⟩ := witnessed (D := D) (k := k) (f := f z) (A := A z) (J z) u x y b
  exact (good a (capt.score.mp win)).admits _ capt yes

theorem Full.supported (all : Full J hh K e f A R) :
    Supported J hh K e S f A R (fun _ _ ↦ 0) := by
  intro z k lo up
  obtain ⟨T,valid,good⟩ := all z k lo up
  refine ⟨T,valid,?_⟩
  have nil : {x | ¬ ok J hh K e f A z k T x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x miss ↦ miss (good x)
  rw [nil,measureReal_empty]

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in

theorem Full.each {T' : Tasks.Task bits m q N}
    (all : Full J hh K e f A R)
    (imp : ∀ z k u U, R z U → ∀ xs, xs ⊆ admits (F z k u) k U → T' z k u xs) :
    Tasks.Full J hh K e f A T' := by
  intro z k lo up u
  obtain ⟨T,valid,good⟩ := all z k lo up
  apply imp z k u T valid
  rintro _ ⟨⟨win,⟨x,y⟩,b,rfl⟩,yes⟩
  exact (good x).holds (F z k u) u y b win yes

theorem Supported.tasks {T' : Tasks.Task bits m q N}
    (all : Supported J hh K e S f A R err)
    (imp : ∀ z k u U, R z U → T' z k u (admits (F z k u) k U)) :
    Tasks.Supported J hh K e S f A T' err := by
  intro z k lo up
  obtain ⟨T,valid,good⟩ := all z k lo up
  refine ⟨fun _ ↦ err z k,fun u ↦ ?_,(mean_const ((J z).nonempty (bits z)) _).le⟩
  refine ⟨_,imp z k u T valid,le_trans ?_ good⟩
  let μ := draws (S z) (m z) (q z) (h z)
  let E := {x | ¬ ok J hh K e f A z k T x}
  have fst : MeasurePreserving Prod.fst (law μ (uniform (bits z))) μ := measurePreserving_fst
  have upper : (law μ (uniform (bits z))).real (Prod.fst ⁻¹' toMeasurable μ E) = μ.real E := by
    rw [fst.measureReal_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measureReal_def,measure_toMeasurable,measureReal_def]
  refine le_trans (measureReal_mono ?_) upper.le
  rintro ⟨x,y⟩ miss
  apply subset_toMeasurable μ E
  intro good
  exact miss (ok.holds (show ok J hh K e f A z k T x from good) (F z k u) u y)

theorem profiles (F : Fields bits m q N W) (pB : PolyBound B)
    (support : Supported J hh K e S f A (few m q B) err) (rare : UniformSmall (magnitude err)) :
    Fits J hh K e S f A F :=
  ⟨B,err,pB,rare,support.tasks (F := F) fun _ _ _ _ h ↦ Small.profiles h _ _⟩

theorem learnable (F : Fields bits m q N W) (pm : PolyBound m) (pq : PolyBound q)
    (support : Supported J hh K e S f A (low m q d) err) (rare : UniformSmall (magnitude err)) :
    Learnable J hh K e S f A F :=
  VCD.learnable (d := d) pm pq
    (support.tasks (F := F) fun _ _ _ _ h ↦ Low.limited h _ _) rare

variable (bits N) (pm : PolyBound m) (pq : PolyBound q)

def reader : Programs (Peel.Product.Rows.fields bits m q N) :=
  Greedy.Meter.programs (Teach.Meter.Catalog.constant m q) bits N

theorem fast (m q : Nat → Nat) : Greedy.Meter.Ready (reader (m := m) (q := q) bits N) :=
  Greedy.Meter.catalog_ready _ _ _ (Teach.Meter.Catalog.constant_ready m q)

def base : FixedCoins.Algorithms Nat bits m q N :=
  VCD.base (reader bits N) pm pq (PolyBound.const 1) (fast bits N m q)

def directory : FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Meter.wrap pm pq (base bits N pm pq)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (i d : Nat) : SameTraining ((directory bits N pm pq) i d).plan J P h :=
  VCD.sameTraining (reader bits N) pm pq (PolyBound.const 1) (fast bits N m q) i d

variable (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
include lim

theorem adequate (pB : PolyBound B)
    (support : Supported J hh K e S f A (few m q B) err) (rare : UniformSmall (magnitude err)) :
    Adequate (base bits N pm pq) J hh K e S f A :=
  Fits.adequate (reader bits N) pm pq (PolyBound.const 1) (fast bits N m q) lim
    (profiles _ pB support rare)

theorem adequate_low (support : Supported J hh K e S f A (low m q d) err)
    (rare : UniformSmall (magnitude err)) : Adequate (base bits N pm pq) J hh K e S f A :=
  Learnable.adequate (reader bits N) pm pq (PolyBound.const 1) (fast bits N m q) lim
    (learnable _ pm pq support rare)

theorem of_full (pB : PolyBound B) (all : Full J hh K e f A (few m q B)) :
    Adequate (base bits N pm pq) J hh K e S f A :=
  adequate bits N pm pq lim pB all.supported Teach.no_exceptions

theorem of_low (all : Full J hh K e f A (low m q d)) :
    Adequate (base bits N pm pq) J hh K e S f A :=
  adequate_low bits N pm pq lim all.supported Teach.no_exceptions

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
