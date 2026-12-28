module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelivery
public import Proofs.BeeKEM.Security.CommonRouteRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

variable (F : Mask m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Slot q) (b : Bool) (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    (e : P.SK ↪ Bits n) (B : Player P n m)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def flexGap : ℝ :=
  let J := source (P := P) m n h j depth
  let D := flex F depth test hh fill k pad i j b A enc
  let μ := Flex.tapes (Plain.supply S n m q h) n h (count m q h)
  (∑ l, diff (Batch.hkr μ (J.hk l (D.nike l)))) +
  (∑ l, diff (Batch.cpa μ (J.se l (D.se l))))

noncomputable def rawGap : ℝ :=
  let J := source (P := P) m n h j depth
  let D := raw F depth test hh fill k pad i j b e B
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
    J.flexProb (flex F depth test hh fill k pad i j b A enc) (Plain.supply S n m q h) cut =
      ∑ c : Code F h, if c.profile.keep j = depth then
        J.flexProb (flexCell c.profile (score test hh i c) hh fill k A pad i j b enc) (Plain.supply S n m q h) cut else 0 := by
  let _ : Countable (FlexTrial P n m q h) := Common.Route.flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := Common.Route.flexMeas
  exact mass (Flex.samples (Plain.supply S n m q h) n h (count m q h))
    (fun w ↦ (flex F depth test hh fill k pad i j b A enc).run cut (J.load w))
    (fun c : Code F h ↦ fun w ↦ (flexCell c.profile (score test hh i c) hh fill k A pad i j b enc).run cut (J.load w))
    (fun c ↦ c.profile.keep j = depth) (fun w ↦ flex_run_sum F depth test hh fill k pad i j b A enc cut (J.load w))

theorem raw_rate (cut : Nat) :
    J.rawProb (raw F depth test hh fill k pad i j b e B) (Plain.supply S n m q h) cut =
      ∑ c : Code F h, if c.profile.keep j = depth then
        J.rawProb (rawCell c.profile (score test hh i c) hh e fill k B pad i j b) (Plain.supply S n m q h) cut else 0 := by
  let _ : Countable (Plain.Trial P n m q h) := Common.Route.rawCount
  let _ : MeasurableSingletonClass (Plain.Trial P n m q h) := Common.Route.rawMeas
  exact mass (Raw.samples (Plain.supply S n m q h) n h (count m q h))
    (fun w ↦ (raw F depth test hh fill k pad i j b e B).run cut (J.load w))
    (fun c : Code F h ↦ fun w ↦ (rawCell c.profile (score test hh i c) hh e fill k B pad i j b).run cut (J.load w))
    (fun c ↦ c.profile.keep j = depth) (fun w ↦ raw_run_sum F depth test hh fill k pad i j b e B cut (J.load w))

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
