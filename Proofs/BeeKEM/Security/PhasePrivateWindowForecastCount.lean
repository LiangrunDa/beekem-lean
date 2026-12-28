module

public import Proofs.BeeKEM.Security.PhasePrivateWindowForecast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N n a : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

open Pack.Labeling (Limits Buckets Site coor)
open Neighborhood (Coord value)
open Joint (limits)
open Peel.Product
open Sampler.Bucket (Layout)

namespace Forecast

section Local

variable {m q : Nat} (D : Forecast m q) (k : Nat) (t : Transcript (User m))

def required (q : Nat) (t : Transcript (User m)) (c : Coord m q) :=
  value (Common.least q (Common.all m) t) c

def constrained (q k : Nat) (t : Transcript (User m)) (c : Coord m q) :=
  required q t c || !(Pack.Labeling.permitted k t c)

def wrong (c : Coord m q) : Bool :=
  if (D.predict t c).1 then !(Pack.Labeling.permitted k t c) else required q t c

def undecided : Finset (Coord m q) :=
  Finset.univ.filter fun c ↦ (D.predict t c).2 = true ∧ constrained q k t c = true

def mistakes : Finset (Coord m q) :=
  Finset.univ.filter fun c ↦ ¬ (D.predict t c).2 = true ∧ D.wrong k t c = true

def Good (a b : Nat) : Prop :=
  Common.clear q (Common.all m) k t = true ∧
    (D.undecided k t).card ≤ a ∧ (D.mistakes k t).card ≤ b

local notation "T₀" => limits D.field k t

theorem wrong_eq (c : Coord m q) :
    (T₀).change D.groups.base c = D.wrong k t c := by
  simp only [Limits.change,groups,lookup_site,wrong]
  rfl

theorem constrained_iff (c : Coord m q) :
    ((T₀).change D.groups.base c = true ∨ (T₀).keep D.groups.base c = true) ↔
      constrained q k t c = true := by
  rw [Limits.change,Limits.keep,constrained,Bool.or_eq_true]
  change ((if _ then _ else (T₀).low c) = true ∨
    (if _ then (T₀).low c else _) = true) ↔ (T₀).low c = true ∨ (!(T₀).high c) = true
  split <;> simp only [or_comm]

theorem pins_eq : Mixed.first mode (Fraction.pins D.groups T₀) =
    (D.undecided k t).image (D.addr t) := by
  ext i
  simp only [Mixed.first,Finset.mem_filter,Fraction.mem_pins,constrained_iff,bit_site,
    Option.some.injEq,Finset.mem_image,undecided,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨c,h,rfl⟩,h'⟩
    rw [addr,mode_number] at h'
    exact ⟨c,⟨h',h⟩,rfl⟩
  rintro ⟨c,⟨h',h⟩,rfl⟩
  exact ⟨⟨c,h,rfl⟩,(mode_number c _).trans h'⟩

theorem marked_eq :
    ((Mixed.rest mode (Fraction.pins D.groups T₀)).filter fun i ↦
      D.groups.marked T₀ i = true) = (D.mistakes k t).image (D.addr t) := by
  ext i
  simp only [Finset.mem_filter,Mixed.rest,Buckets.marked_iff,Fraction.mem_pins,
    bit_site, Option.some.injEq, Finset.mem_image,mistakes,Finset.mem_univ,true_and,
    wrong_eq]
  constructor
  · rintro ⟨⟨_,no⟩,⟨c,h,rfl⟩⟩
    rw [addr,mode_number] at no
    exact ⟨c,⟨no,h⟩,rfl⟩
  rintro ⟨c,⟨no,h⟩,rfl⟩
  exact ⟨⟨⟨c,Or.inl h,rfl⟩,fun h' ↦ no ((mode_number c _).symm.trans h')⟩,⟨c,h,rfl⟩⟩

theorem few {a b : Nat} (ok : D.Good k t a b) :
    Mixed.Few mode D.groups T₀ a b := by
  rw [Mixed.Few,pins_eq,marked_eq,Finset.card_image_of_injective _ (D.injective t),
    Finset.card_image_of_injective _ (D.injective t)]
  exact ⟨D.separated k t ok.1,ok.2⟩

end Local

end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
