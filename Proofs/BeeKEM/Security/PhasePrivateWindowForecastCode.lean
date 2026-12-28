module

public import Proofs.BeeKEM.Security.PhasePrivateWindowForecastCount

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

variable {m q : Nat} (D : Forecast m q)

def Within (u : Nat) : Prop :=
  (∀ x, (D.initial x).steps ≤ u) ∧ ∀ i xs, xs.length ≤ q+1 →
    Cost.ViewBound xs (q+1) → (D.row i xs).steps ≤ u

def program : Mixed.Program D.field D.groups mode where
  field :=
    ⟨fun i xs ↦
      let t := D.row i xs
      ⟨encode t.value,t.steps+10⟩,fun _ _ ↦ rfl⟩
  base :=
    ⟨fun s ↦
      let t := D.lookup s
      ⟨t.value.1,t.steps+1⟩,fun _ ↦ rfl⟩
  addr :=
    ⟨fun s ↦
      let t := D.lookup s
      ⟨some (number (coor s) t.value.2),t.steps+12⟩,fun _ ↦ rfl⟩
  read i := ⟨mode i,7⟩
  value _ := rfl

theorem program_fast {u : Nat} (ready : D.Within u) : D.program.Within (u+24) := by
  have low (s : Site m q) : (D.lookup s).steps ≤ u+9 := by
    cases s with
    | inl x => exact (ready.1 x).trans (Nat.le_add_right _ _)
    | inr y => exact Nat.le_add_left _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro i xs len view
    change (D.row i xs).steps + 10 ≤ u+24
    have := ready.2 i xs len view
    omega
  · intro s
    change (D.lookup s).steps + 1 ≤ u+24
    have := low s
    omega
  · intro s
    change (D.lookup s).steps + 12 ≤ u+24
    have := low s
    omega
  exact fun _ ↦ Nat.le_trans (by decide : 7 ≤ 24) (Nat.le_add_left _ _)

end Local

abbrev Models (m q r : Nat → Nat) :=
  ∀ z, Fin (count r z) → Nat → Tick (Forecast (m z) (q z))

def slots (m q : Nat → Nat) (z : Nat) := length (m z) (q z)

theorem slots_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (slots m q) :=
  ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))).mul (PolyBound.const 2)

variable (C : Models m q r)

def Fast : Prop := ∃ p, PolyBound p ∧ ∀ z j k, 1 ≤ k →
  (C z j k).steps ≤ p z ∧ (C z j k).value.Within (p z)

def layout : Layout m q r (slots m q) (fun _ ↦ 4) where
  field z j k := (C z j k).value.field
  groups z j k := (C z j k).value.groups
  mode _ _ _ := mode
  compile z j k := ⟨(C z j k).value.program,(C z j k).steps+4⟩

theorem fast (ready : Fast C) : (layout C).Fast := by
  obtain ⟨p,pp,ok⟩ := ready
  refine ⟨_,pp.add (PolyBound.const 24),?_⟩
  intro z j k hk
  obtain ⟨init,steps⟩ := ok z j k hk
  exact ⟨Nat.add_le_add init (by decide : 4 ≤ 24),program_fast _ steps⟩

end Forecast

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
