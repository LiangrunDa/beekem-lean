module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredWeighted
public import Proofs.BeeKEM.Security.PhaseCostPrunePeelRows
public import Proofs.BeeKEM.Security.CommonIntervalTouched

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Fair

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Peel.Product
open Neighborhood (Coord value)
open Pack (Labeling)
open Common.Pins (positions mem_fixed positions_length)

section One

variable {m q k W : Nat} {F : Feature m q W} {v : Trace m}

theorem subset (yes : possible q k v = true) :
    Fraction.pins (Rows.table m q) (Joint.limits F k v) ⊆
      (positions q (Common.all m) k v).image (Rows.index m q) := by
  have good := (Common.exists_valid_iff_least.mp (Common.clear_iff.mp yes)).ceiling_valid
  intro i hit
  obtain ⟨c,used,atC⟩ := (Fraction.mem_pins ..).mp hit
  refine Finset.mem_image.mpr ⟨c,mem_fixed.mpr ?_,?_⟩
  · rcases used with force | keep
    · exact Or.inl force
    right
    apply Bool.eq_false_iff.mpr
    intro on
    have allow := Labeling.wallet_iff_permitted.mp good.2.2 c on
    change (!(Labeling.permitted k v c)) = true at keep
    simp [allow] at keep
  simpa only [Rows.table,Labeling.Limits.coor_site,Option.some.injEq] using atC

theorem length (yes : possible q k v = true) :
    (Fraction.pins (Rows.table m q) (Joint.limits F k v)).card + challengeCount v.log ≤
      v.log.length :=
  (Nat.add_le_add_right ((Finset.card_le_card (subset yes)).trans Finset.card_image_le)
    _).trans (positions_length yes)

theorem good (xs : Set (Trace m)) (yes : ∀ v ∈ xs, possible q k v = true)
    (short : ∀ v ∈ xs, v.log.length ≤ q+1) :
    Peel.Good F k (2^(q+1)) xs
      (Peel.Product.action (Peel.Product.fair (Rows.width m q))
        (Peel.Product.tests (Rows.table m q) F k)) := by
  apply Peel.Product.of_few
  · exact fun v hit ↦ Rows.separated ((Joint.sound_iff v).mpr (Common.clear_iff.mp (yes v hit)))
  exact fun v hit ↦ (Nat.le_add_right _ _).trans
    ((length (F := F) (yes v hit)).trans (short v hit))

end One

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

def odds (bits m q N : Nat → Nat) : Peel.Product.Distributions bits q N (Rows.dims m q) :=
  fun z _ _ ↦ Peel.Product.fair (Rows.width (m z) (q z))

def actions (bits m q N : Nat → Nat) :=
  Peel.Product.actions (Rows.fields bits m q N) (Rows.tables bits m q N) (odds bits m q N)

theorem full (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) :
    Rounds.Full J hh K e f A (Rows.fields bits m q N) (actions bits m q N)
      (fun z ↦ 2^(q z+1)) := by
  intro z k _ _ u
  apply good
  · exact fun _ mem ↦ mem.2
  rintro _ ⟨⟨_,ω,b,rfl⟩,_⟩
  exact Cap.outputs_length lim J hh K e f z k u ω b

def catalog (bits m q N : Nat → Nat) :
    Peel.Product.Meter.Catalog (Rows.fields bits m q N) (Rows.tables bits m q N)
      (odds bits m q N) (fun _ ↦ 1) :=
  fun z k u ↦
    let s := Rows.software bits m q N z k u
    ⟨⟨s.value.field,s.value.base,s.value.addr,Peel.Product.Meter.Weights.fair _⟩,s.steps+1⟩

variable (bits N) (pm : PolyBound m) (pq : PolyBound q)
    (power : PolyBound (fun z ↦ 2^(q z+1)))

include pm pq in
theorem fast : Peel.Product.Meter.Fast (catalog bits m q N) := by
  obtain ⟨p,pp,ready⟩ := Rows.software_ready bits m q N
  refine ⟨Rows.width_poly pm pq,PolyBound.const 1,_,pp.add (PolyBound.const 1),?_⟩
  intro z k hk u
  obtain ⟨build,run⟩ := ready z k hk u
  exact ⟨Nat.add_le_add_right build _,
    fun i xs len views ↦ (run.field i xs len views).trans (Nat.le_add_right _ _),
    fun s ↦ (run.base s).trans (Nat.le_add_right _ _),
    fun s ↦ (run.addr s).trans (Nat.le_add_right _ _),
    fun _ _ ↦ Nat.le_add_left _ _⟩

def base : FixedCoins.Algorithms Unit bits m q N :=
  Weighted.base (catalog bits m q N) (fast bits N pm pq) (fun _ ↦ by positivity)
    pm pq power (PolyBound.const 1)

def directory : FixedCoins.Algorithms Unit bits m q N :=
  Meter.wrap pm pq (base bits N pm pq power)

theorem sameTraining (i : Unit) (d : Nat) :
    SameTraining ((directory bits N pm pq power) i d).plan J P h :=
  Weighted.sameTraining (catalog bits m q N) (fast bits N pm pq) (fun _ ↦ by positivity)
    pm pq power (PolyBound.const 1) i d

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) :
    Adequate (base bits N pm pq power) J hh K e S f A :=
  Rounds.of_full (Peel.Product.Meter.software (catalog bits m q N))
    (fun _ ↦ by positivity) pm pq power (PolyBound.const 1)
    (Peel.Product.Meter.fast _ (fast bits N pm pq) pm pq) lim (full lim)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Fair
