module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetRow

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

open Forecast (expanded)
open Automatic (sheet ceiling)
open Separation (Indices Rows inside excess)
open Pinned.Ancestry (groups audit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pL : PolyBound L) (pos : ∀ z, 0 < L z)

include pm pq room ok pL pos

theorem flex_gap (sec : WithRegistration S (expanded m q) reveal (taggedSheets pm pq S L))
    (T : FlexCase P bits m q) :
    ∃ (d : Indices q L) (j : Tokens m (expanded m q)) (c : TaggedSheet P bits m q L) (ε : Nat → ℝ≥0∞),
      c.val.flags = sheet m (fun z ↦ (T.d z).2.2.1) d ∧
      FlexMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → ENNReal.ofReal |totalFlex hh S T.player z k -
        flexEvent hh S T (Separation.excess T.d L) z (clipped q z k)| ≤
        ε z + (charge m q L z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.val.C.player z 1 := by
  obtain ⟨w,d,top⟩ := table_peak (Separation.flexRows hh S T.d T.player) pos
  obtain ⟨B,ord,fast,rate⟩ := flex_row (hh := hh) (S := S) pm pq room pL w d T
  obtain ⟨j,c,ε,flags,mark,small,le⟩ := flex_sheet_reduce pm pq ok sec
    (PolyBound.const 0) ⟨(fun z ↦ (T.d z).2.2.1),d,rfl⟩ ord fast
  refine ⟨d,j,c,_,flags,mark,small.mul_poly (FilterBook.count_poly pq pL),fun z k hk ↦ ?_⟩
  rw [Disclosure.flex_capped hh S T.player z k,← Separation.flex_rest,
    Separation.flex_decompose hh S T.d L T.before]
  have best := top z k hk
  rw [rate] at best
  apply best.trans
  rw [charge,Nat.cast_mul,mul_assoc]
  exact (mul_le_mul_right (le z) _).trans (by rw [mul_add]; exact le_rfl)

theorem raw_gap (sec : WithRegistration S (expanded m q) reveal (plainSheets pm pq S L))
    (out : ∀ c : PlainSheet P bits m q L, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (sheetRoot pm pq S L c))
    (A : RawCase P bits m q) :
    ∃ (d : Indices q L) (j : Tokens m (expanded m q)) (c : PlainSheet P bits m q L) (ε : Nat → ℝ≥0∞),
      c.val.flags = sheet m (fun z ↦ (A.d z).2.2.1) d ∧
      RawMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → ENNReal.ofReal |totalRaw m q h hh S A.player z k -
        rawEvent hh S A (Separation.excess A.d L) z (clipped q z k)| ≤
        ε z + (charge m q L z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.val.C.player (expanded m q) z 1 := by
  obtain ⟨w,d,top⟩ := table_peak (Separation.rawRows hh S A.d A.player) pos
  obtain ⟨B,ord,fast,rate⟩ := raw_row (hh := hh) (S := S) pm pq room pL w d A
  obtain ⟨j,c,ε,flags,mark,small,le⟩ := raw_sheet_reduce pm pq ok sec out
    (PolyBound.const 0) ⟨(fun z ↦ (A.d z).2.2.1),d,rfl⟩ ord fast
  refine ⟨d,j,c,_,flags,mark,small.mul_poly (FilterBook.count_poly pq pL),fun z k hk ↦ ?_⟩
  rw [Disclosure.raw_capped hh S A.player z k,← Separation.raw_rest,
    Separation.raw_decompose hh S A.d L A.before]
  have best := top z k hk
  rw [rate] at best
  apply best.trans
  rw [charge,Nat.cast_mul,mul_assoc]
  exact (mul_le_mul_right (le z) _).trans (by rw [mul_add]; exact le_rfl)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
