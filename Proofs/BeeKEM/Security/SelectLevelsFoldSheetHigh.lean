module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSheetWhole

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
include pm pq room ok

section
variable (sec : WithRegistration S (expanded m q) reveal (taggedSheets pm pq S L))
    (pass : FlexSheets S m q L)
include sec pass pL pos

theorem flex_tail (T : FlexCase P bits m q) :
    UniformSmall (flexKI S hh T.player) ↔
      WindowSmall q (flexEvent hh S T (Separation.excess T.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := flex_gap (hh := hh) pm pq room ok pL pos sec T
  have close : Residual.Close (totalFlex hh S T.player)
      (fun z k ↦ flexEvent hh S T (Separation.excess T.d L) z (clipped q z k)) :=
    ⟨_,small.add ((pass c j mark).mul_poly (charge_poly pm pq pL)),low⟩
  rw [Phase.Private.flex_eq,close.iff_small,window_iff]

theorem flex_tail_test :
    Target.FlexTest hh S m q ↔ ∀ T : FlexCase P bits m q,
      WindowSmall q (flexEvent hh S T (Separation.excess T.d L)) := by
  constructor
  · exact fun all T ↦ (flex_tail pm pq room ok pL pos sec pass T).mp
      (all _ _ T.fast T.before)
  exact fun each d σ B fast before ↦
    (flex_tail pm pq room ok pL pos sec pass ⟨σ,d,B,fast,before⟩).mpr (each _)

end

theorem flex_sheets_suffices (size : PolyBound (ceiling m q))
    (sec : WithRegistration S (expanded m q) reveal (taggedSheets pm pq S (ceiling m q)))
    (pass : FlexSheets S m q (ceiling m q)) :
    ∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.TaggedKI hh S m q r := by
  intro r pr σ T fee
  obtain ⟨j,c,ε,mark,small,low⟩ := flex_all_windows (hh := hh) pm pq room ok size pr sec fee
  exact ⟨_,small.add ((pass c j mark).mul_poly (totalCharge_poly pm pq size)),low⟩

section
variable (sec : WithRegistration S (expanded m q) reveal (plainSheets pm pq S L))
    (out : ∀ c : PlainSheet P bits m q L, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (sheetRoot pm pq S L c))
    (pass : RawSheets S m q L)
include sec out pass pL pos

theorem raw_tail (A : RawCase P bits m q) :
    UniformSmall (rawKI S hh A.player q) ↔
      WindowSmall q (rawEvent hh S A (Separation.excess A.d L)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := raw_gap (hh := hh) pm pq room ok pL pos sec out A
  have close : Residual.Close (totalRaw m q h hh S A.player)
      (fun z k ↦ rawEvent hh S A (Separation.excess A.d L) z (clipped q z k)) :=
    ⟨_,small.add ((pass c j mark).mul_poly (charge_poly pm pq pL)),low⟩
  rw [Phase.Private.raw_eq,close.iff_small,window_iff]

theorem raw_tail_test :
    Target.RawTest hh S m q ↔ ∀ A : RawCase P bits m q,
      WindowSmall q (rawEvent hh S A (Separation.excess A.d L)) := by
  constructor
  · exact fun all A ↦ (raw_tail pm pq room ok pL pos sec out pass A).mp
      (all _ _ A.fast A.before)
  exact fun each d σ B fast before ↦
    (raw_tail pm pq room ok pL pos sec out pass ⟨σ,d,B,fast,before⟩).mpr (each _)

end

theorem raw_sheets_suffices (size : PolyBound (ceiling m q))
    (sec : WithRegistration S (expanded m q) reveal (plainSheets pm pq S (ceiling m q)))
    (out : ∀ c : PlainSheet P bits m q (ceiling m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (sheetRoot pm pq S (ceiling m q) c))
    (pass : RawSheets S m q (ceiling m q)) :
    ∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.PlainKI hh S m q r := by
  intro r pr σ A fee
  obtain ⟨j,c,ε,mark,small,low⟩ := raw_all_windows (hh := hh) pm pq room ok size pr sec out fee
  exact ⟨_,small.add ((pass c j mark).mul_poly (totalCharge_poly pm pq size)),low⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
