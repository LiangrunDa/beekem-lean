module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayComponent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Pinned.Ancestry (audit)
include room ok

theorem FlexPlan.bound (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
    (J : FlexPlan P bits m q) :
    ∃ (j : Cells J.C.d) (ε : Nat → ℝ≥0∞), Negligible ε ∧
      ∀ z, magnitude (flexEvent hh S J.C (event J.u)) z (J.w.win z) ≤
        ε z + (Primary.width J.C.d z : ℝ≥0∞) *
          magnitude (flexEvent (Varying.positive (expanded m q)) S (J.output pm pq S j).C (vote m)) z 1 := by
  let a := J.run pm pq S
  obtain ⟨ε,small,low⟩ := one_bound (J.audit_close pm pq ok sec)
  obtain ⟨j,top⟩ := largest (audit pm (Forecast.poly pm pq) a.C.d) a.C.d
    (Primary.groups pm (Forecast.poly pm pq) a.C.d)
    (flexScore (Varying.positive (expanded m q)) S a.C) (flex_additive (Varying.positive (expanded m q)) S a.C)
  refine ⟨j,ε,small,fun z ↦ ?_⟩
  rw [← J.rate pm pq j z]
  simp only [magnitude,← J.total (hh := hh) (S := S) pm pq room]
  exact (low z).trans (add_le_add_right (top z) _)

theorem RawPlan.bound (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J))
    (J : RawPlan P bits m q) :
    ∃ (j : Cells J.C.d) (ε : Nat → ℝ≥0∞), Negligible ε ∧
      ∀ z, magnitude (rawEvent hh S J.C (event J.u)) z (J.w.win z) ≤
        ε z + (Primary.width J.C.d z : ℝ≥0∞) *
          magnitude (rawEvent (Varying.positive (expanded m q)) S (J.output pm pq S j).C (vote m)) z 1 := by
  let a := J.run pm pq S
  obtain ⟨ε,small,low⟩ := one_bound (J.audit_close pm pq ok sec out)
  obtain ⟨j,top⟩ := largest (audit pm (Forecast.poly pm pq) a.C.d) a.C.d
    (Primary.groups pm (Forecast.poly pm pq) a.C.d)
    (rawScore (Varying.positive (expanded m q)) S a.C) (raw_additive (Varying.positive (expanded m q)) S a.C)
  refine ⟨j,ε,small,fun z ↦ ?_⟩
  rw [← J.rate pm pq j z]
  simp only [magnitude,← J.total (hh := hh) (S := S) pm pq room]
  exact (low z).trans (add_le_add_right (top z) _)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
