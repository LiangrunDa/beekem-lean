module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayBound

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

include room ok

def flex_plan (C : FlexCase P bits m q) (B : Split C.d) (s : Schedule q)
    (r : Pinned.Choice B.G) : FlexPlan P bits m q :=
  ⟨C,s,fun z ↦ B.table z (r z),Pinned.cell C.d B.G B.accept r,B.guarded r⟩

theorem flex_split (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
    (C : FlexCase P bits m q) (B : Split C.d) :
    ∃ (w : Schedule q) (r : Pinned.Choice B.G) (j : Cells C.d) (ε : Nat → ℝ≥0∞),
      Negligible ε ∧
      ∀ z k, 1 ≤ k → magnitude (flexEvent hh S C (event B.accept)) z (clipped q z k) ≤
        ε z + ((B.G.size z * Primary.width C.d z : Nat) : ℝ≥0∞) *
          magnitude (flexEvent (Varying.positive (expanded m q)) S
            ((flex_plan C B w r).output pm pq S j).C (vote m)) z 1 := by
  obtain ⟨w,r,high⟩ := B.peak_cell (flexScore hh S C) (flex_additive hh S C)
  obtain ⟨j,ε,small,low⟩ :=
    (flex_plan C B w r).bound (hh := hh) pm pq room ok sec
  refine ⟨w,r,j,_,small.mul_poly B.G.poly,fun z k hk ↦ ?_⟩
  rw [Nat.cast_mul,mul_assoc,← mul_add]
  exact (high z k hk).trans (mul_le_mul_right (low z) _)

def raw_plan (C : RawCase P bits m q) (B : Split C.d) (s : Schedule q)
    (r : Pinned.Choice B.G) : RawPlan P bits m q :=
  ⟨C,s,fun z ↦ B.table z (r z),Pinned.cell C.d B.G B.accept r,B.guarded r⟩

theorem raw_split (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J))
    (C : RawCase P bits m q) (B : Split C.d) :
    ∃ (w : Schedule q) (r : Pinned.Choice B.G) (j : Cells C.d) (ε : Nat → ℝ≥0∞),
      Negligible ε ∧
      ∀ z k, 1 ≤ k → magnitude (rawEvent hh S C (event B.accept)) z (clipped q z k) ≤
        ε z + ((B.G.size z * Primary.width C.d z : Nat) : ℝ≥0∞) *
          magnitude (rawEvent (Varying.positive (expanded m q)) S
            ((raw_plan C B w r).output pm pq S j).C (vote m)) z 1 := by
  obtain ⟨w,r,high⟩ := B.peak_cell (rawScore hh S C) (raw_additive hh S C)
  obtain ⟨j,ε,small,low⟩ :=
    (raw_plan C B w r).bound (hh := hh) pm pq room ok sec out
  refine ⟨w,r,j,_,small.mul_poly B.G.poly,fun z k hk ↦ ?_⟩
  rw [Nat.cast_mul,mul_assoc,← mul_add]
  exact (high z k hk).trans (mul_le_mul_right (low z) _)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
