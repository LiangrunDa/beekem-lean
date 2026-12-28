module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDispatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Fold (bit)

theorem add_mass {Ω I : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Bool) (g : I → Ω → Bool)
    (point : ∀ x, bit (f x) = ∑ i, bit (g i x)) :
    μ.real {x | f x = true} = ∑ i, μ.real {x | g i x = true} :=
  Fold.mass μ f g (fun _ ↦ True) point

variable (C : Policy m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    (e : P.SK ↪ Bits n) (B : Player P n m)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def flexGap : ℝ :=
  let J := Fold.source (P := P) m n h j depth
  let D := flex C depth test hh fill k pad i j b A enc
  let μ := Flex.tapes (Plain.supply S n m q h) n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l))))

noncomputable def rawGap : ℝ :=
  let J := Fold.source (P := P) m n h j depth
  let D := raw C depth test hh fill k pad i j b e B
  let R := Plain.supply S n m q h
  let μ := Raw.tapes R n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l)))) +
  (∑ l, diff (J.outRate D R l))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (J : Boundary.Source P (Plain.Reserve P n m q h) h (count m q h))

theorem flex_rate (cut : Nat) :
    J.flexProb (flex C depth test hh fill k pad i j b A enc) (Plain.supply S n m q h) cut =
      ∑ x : Rows q,
        J.flexProb (Fold.flex (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc) (Plain.supply S n m q h) cut := by
  let _ : Countable (FlexTrial P n m q h) := Common.Route.flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := Common.Route.flexMeas
  exact add_mass (Flex.samples (Plain.supply S n m q h) n h (count m q h))
    (fun w ↦ (flex C depth test hh fill k pad i j b A enc).run cut (J.load w))
    (fun (x : Rows q) w ↦ (Fold.flex (C.mask x) depth (ballot C test k x) hh fill k pad i j b A enc).run cut (J.load w))
    (fun w ↦ flex_run_sum C depth test hh fill k pad i j b A enc cut (J.load w))

theorem raw_rate (cut : Nat) :
    J.rawProb (raw C depth test hh fill k pad i j b e B) (Plain.supply S n m q h) cut =
      ∑ x : Rows q,
        J.rawProb (Fold.raw (C.mask x) depth (ballot C test k x) hh fill k pad i j b e B) (Plain.supply S n m q h) cut := by
  let _ : Countable (Plain.Trial P n m q h) := Common.Route.rawCount
  let _ : MeasurableSingletonClass (Plain.Trial P n m q h) := Common.Route.rawMeas
  exact add_mass (Raw.samples (Plain.supply S n m q h) n h (count m q h))
    (fun w ↦ (raw C depth test hh fill k pad i j b e B).run cut (J.load w))
    (fun (x : Rows q) w ↦ (Fold.raw (C.mask x) depth (ballot C test k x) hh fill k pad i j b e B).run cut (J.load w))
    (fun w ↦ raw_run_sum C depth test hh fill k pad i j b e B cut (J.load w))

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
