module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetBounded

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

variable {S : Setup P bits} {reveal : Bool} (pm : PolyBound m) (ok : S.Fast)
    (pL : PolyBound L) (pos : ∀ z, 0 < L z) (small : Negligible S.honestError)

include pm ok pL pos small

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S (expanded m q) reveal
    (taggedSheets pm pq S L))
include sec

theorem flex_sheets_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → FlexAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → FlexSheets S m q L) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ T : FlexCase P bits m q,
        WindowSmall q (flexEvent hh S T (Separation.excess T.d L))) := by
  constructor
  · intro all
    have pass (q) (pq : PolyBound q) : FlexSheets S m q L := by
      intro a _ _
      have p := Forecast.poly pm pq
      exact (all _ p (Varying.positive (expanded m q)) (poly_height p)
        (Family.enough _) (PolyBound.const 0) a.val.C.player a.val.C.fast).1.schedule
          (fun _ ↦ 1) (fun _ ↦ le_rfl)
    refine ⟨pass,fun q pq {_} hh ph room ↦ ?_⟩
    exact (flex_tail_test pm pq room ok pL pos (sec q pq) (pass q pq)).mp
      ((Target.flex_all pm ok.bits pq ph room small).mp (all q pq hh ph room))
  rintro ⟨pass,high⟩ q pq h hh ph room
  exact (Target.flex_all pm ok.bits pq ph room small).mpr
    ((flex_tail_test pm pq room ok pL pos (sec q pq) (pass q pq)).mpr
      (high q pq hh ph room))

end

section
variable (sec : ∀ q, ∀ pq : PolyBound q, WithRegistration S (expanded m q) reveal
    (plainSheets pm pq S L))
    (out : ∀ q, ∀ pq : PolyBound q, ∀ c : PlainSheet P bits m q L,
      RandomBits.Unary.Root S.S S.T (expanded m q) S.e (sheetRoot pm pq S L c))
include sec out

theorem raw_sheets_budgets :
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → RawAll hh S m q) ↔
    (∀ q : Nat → Nat, PolyBound q → RawSheets S m q L) ∧
    (∀ q : Nat → Nat, PolyBound q → ∀ {h : Nat → Nat} (hh : ∀ z, 0 < h z),
      PolyBound h → (∀ z, Nat.clog 2 (q z+2) ≤ h z) → ∀ A : RawCase P bits m q,
        WindowSmall q (rawEvent hh S A (Separation.excess A.d L))) := by
  constructor
  · intro all
    have pass (q) (pq : PolyBound q) : RawSheets S m q L := by
      intro a _ _
      have p := Forecast.poly pm pq
      exact (all _ p (Varying.positive (expanded m q)) (poly_height p)
        (Family.enough _) (PolyBound.const 0) a.val.C.player a.val.C.fast).1.schedule
          (fun _ ↦ 1) (fun _ ↦ le_rfl)
    refine ⟨pass,fun q pq {_} hh ph room ↦ ?_⟩
    exact (raw_tail_test pm pq room ok pL pos (sec q pq) (out q pq) (pass q pq)).mp
      ((Target.raw_all pm ok.bits pq ph room small).mp (all q pq hh ph room))
  rintro ⟨pass,high⟩ q pq h hh ph room
  exact (Target.raw_all pm ok.bits pq ph room small).mpr
    ((raw_tail_test pm pq room ok pL pos (sec q pq) (out q pq) (pass q pq)).mpr
      (high q pq hh ph room))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
