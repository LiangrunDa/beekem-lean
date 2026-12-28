module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelaySplit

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

def charge (D : Library m q) (d : Target.Selectors m q) (z : Nat) :=
  (D.size z+1) * Primary.width d z

include pm pq in
theorem charge_poly (D : Library m q) (d : Target.Selectors m q) :
    PolyBound (charge D d) :=
  (D.poly.add (PolyBound.const 1)).mul (Primary.width_poly pm pq d)

include room ok

theorem flex_loss (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
    (C : FlexCase P bits m q) (D : Library m q) :
    ∃ (w : Schedule q) (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d) (ε : Nat → ℝ≥0∞),
      Negligible ε ∧ ∀ z k, 1 ≤ k →
        ENNReal.ofReal |totalFlex hh S C.player z k -
          flexEvent hh S C (D.missed C.d) z (clipped q z k)| ≤
        ε z + (charge D C.d z : ℝ≥0∞) *
          magnitude (flexEvent (Varying.positive (expanded m q)) S
            ((flex_plan C (D.split C.d pm pq) w r).output pm pq S j).C (vote m)) z 1 := by
  obtain ⟨w,r,j,ε,small,low⟩ :=
    flex_split (hh := hh) pm pq room ok sec C (D.split C.d pm pq)
  refine ⟨w,r,j,ε,small,fun z k hk ↦ ?_⟩
  rw [D.flex_split C,add_sub_cancel_left,← D.selected C.d pm pq]
  exact low z k hk

theorem raw_loss (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J))
    (C : RawCase P bits m q) (D : Library m q) :
    ∃ (w : Schedule q) (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d) (ε : Nat → ℝ≥0∞),
      Negligible ε ∧ ∀ z k, 1 ≤ k →
        ENNReal.ofReal |totalRaw m q h hh S C.player z k -
          rawEvent hh S C (D.missed C.d) z (clipped q z k)| ≤
        ε z + (charge D C.d z : ℝ≥0∞) *
          magnitude (rawEvent (Varying.positive (expanded m q)) S
            ((raw_plan C (D.split C.d pm pq) w r).output pm pq S j).C (vote m)) z 1 := by
  obtain ⟨w,r,j,ε,small,low⟩ :=
    raw_split (hh := hh) pm pq room ok sec out C (D.split C.d pm pq)
  refine ⟨w,r,j,ε,small,fun z k hk ↦ ?_⟩
  rw [D.raw_split C,add_sub_cancel_left,← D.selected C.d pm pq]
  exact low z k hk

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
