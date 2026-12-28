module

public import Proofs.BeeKEM.Security.SelectLevelsReserveOmitted

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Forecast

open Lottery.Retry (mean)

abbrev Lists (m q : Nat → Nat) := ∀ z, Reserve.Options (m z) (q z)

def choices (p : Lists m q) (r : Nat) : Menus m q :=
  fun z ↦ Reserve.table (p z) r

structure Feasible (p : Lists m q) : Prop where
  live : ∀ z x, (p z x).Nonempty
  cost : PolyBound (fun z ↦ ∏ x, (p z x).card)

def wrong (a : Target.Selectors m q) (p : Lists m q) (r : Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (a z).2.2.1
    Screen.Accept k i.val t ∧ r < (Reserve.outside (p z) (Reserve.plan i t)).card

theorem wrong_eq (a : Target.Selectors m q) (p : Lists m q) (r : Nat) :
    wrong a p r = omitted a (choices p r) := by
  funext z k t
  simp only [wrong,omitted,Reserve.miss,choices,Reserve.listed,not_le]

theorem Feasible.short {p : Lists m q} (good : Feasible p)
    (pm : PolyBound m) (pq : PolyBound q) (r : Nat) : Short (choices p r) := by
  have base := (pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 2))
  obtain ⟨c,t,le⟩ := good.cost.mul (Phase.Learning.BatchFit.Many.Meter.pow_poly base r)
  exact ⟨c,t,fun z hz ↦ (Reserve.table_bound (good.live z) r).trans (le z hz)⟩

def zeros (m q : Nat → Nat) : Lists m q := fun z ↦ Reserve.zero (m z) (q z)

theorem feasible_zero (m q : Nat → Nat) : Feasible (zeros m q) := by
  constructor
  · exact fun _ _ ↦ Finset.singleton_nonempty _
  simpa only [zeros,Reserve.zero,Finset.card_singleton,Finset.prod_const_one] using PolyBound.const 1

def crowded (a : Target.Selectors m q) (r : Nat) : PublicEvent m :=
  fun z k t ↦ let i := (a z).2.2.1
              Screen.Accept k i.val t ∧ r < (Participation.authors i t).card

theorem crowded_eq (a : Target.Selectors m q) (r : Nat) (z k : Nat) (t : Transcript (User (m z)))
    (log : Timing.Actual t.dag t.log) :
    wrong a (zeros m q) r z k t ↔ crowded a r z k t := by
  dsimp only [wrong,crowded,zeros]
  apply and_congr_right
  intro hit
  rw [Reserve.zero_exact log hit.2.2]

theorem crowded_run {P : Suite} {Ω : Type} {n : Nat} (a : Target.Selectors m q) (r : Nat)
    (z k : Nat) (D : Data (User (m z)) Ω P n) (f : Transform Ω n)
    (A : Ω → Veil.Player (User (m z)) P n) (b : Bool) :
    Endpoint.actual D f A k (fun _ ↦ wrong a (zeros m q) r z k) b =
    Endpoint.actual D f A k (fun _ ↦ crowded a r z k) b := by
  ext ω
  exact crowded_eq a r z k _ (Timing.actual_derived D k ω (fun _ ↦ b) (A ω.1) f)

end Forecast

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
