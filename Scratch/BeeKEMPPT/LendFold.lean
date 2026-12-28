module

public import Scratch.BeeKEMPPT.LendFoldBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Levels Levels.Online

variable {P : Suite} {n m q h : Nat}
variable (F B : Mask m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Wide.Slot q) (b : Bool) (A : Family P n m q) (enc : P.DK → Bits n)

theorem run_at {W : Type} {N : Nat} (D : Flex.Delivery P W n h N)
    (E : W → Flex.Delivery P W n h N) (fill_eq : ∀ x, (E x).fill = D.fill)
    (obs : ∀ pool x aux vs d, D.observe pool x aux vs d = (E x).observe pool x aux vs d)
    (cut : Nat) (w : Flex.Sample P W n h N) :
    D.run cut w = (E w.1.1.1.2).run cut w := by
  rw [Flex.Delivery.run,Flex.Delivery.run]
  dsimp only
  rw [obs,fill_eq]

theorem fold_run_sum (cut : Nat) (w : FlexTrial P n m q h) :
    Fold.bit ((fold F B depth test hh fill k pad i j b A enc).run cut w) =
      ∑ c : Code B h, if c.profile.keep j = depth then
        Fold.bit ((flexCell F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc).run
          cut w) else 0 := by
  have left := run_at (fold F B depth test hh fill k pad i j b A enc)
    (fun x ↦ Fold.flex B depth test hh fill k pad i j b (A (funds F hh fill x.1.1.1)) enc)
    (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) cut w
  have right (c : Code B h) :=
    run_at (flexCell F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc)
      (fun x ↦ Levels.flexCell c.profile (Fold.score test hh i c) hh fill k
        (A (funds F hh fill x.1.1.1)) pad i j b enc)
      (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) cut w
  simp only [left,right]
  exact Fold.flex_run_sum B depth test hh fill k pad i j b
    (A (funds F hh fill w.1.1.1.2.1.1.1)) enc cut w

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem fold_rate (J : Boundary.Source P (Plain.Reserve P n m q h) h (count m q h)) (cut : Nat) :
    J.flexProb (fold F B depth test hh fill k pad i j b A enc) (Plain.supply S n m q h) cut =
      ∑ c : Code B h, if c.profile.keep j = depth then
        J.flexProb (flexCell F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc)
          (Plain.supply S n m q h) cut else 0 := by
  let _ : Countable (FlexTrial P n m q h) := Common.Route.flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := Common.Route.flexMeas
  exact Fold.mass (Flex.samples (Plain.supply S n m q h) n h (count m q h))
    (fun w ↦ (fold F B depth test hh fill k pad i j b A enc).run cut (J.load w))
    (fun c : Code B h ↦ fun w ↦
      (flexCell F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc).run cut (J.load w))
    (fun c ↦ c.profile.keep j = depth)
    (fun w ↦ fold_run_sum F B depth test hh fill k pad i j b A enc cut (J.load w))

variable (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include independent

theorem fold_gap :
    foldGap F B depth test hh fill k pad i j b A enc S =
      ∑ c : Code B h, if c.profile.keep j = depth then
        flexDelta F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc S else 0 := by
  let J := Fold.source (P := P) m n h j depth
  let R := Plain.supply S n m q h
  have merged : J.flexProb (fold F B depth test hh fill k pad i j b A enc) R 0 -
      J.flexProb (fold F B depth test hh fill k pad i j b A enc) R (min h J.depth) =
        foldGap F B depth test hh fill k pad i j b A enc S :=
    J.flex_signed _ R independent
  rw [← merged,fold_rate,fold_rate,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases same : c.profile.keep j = depth
  · have eq : J = rowSource c.profile j := Fold.source_eq _ _ _ same
    rw [ite_eq_left same,ite_eq_left same,ite_eq_left same,eq]
    exact (rowSource c.profile j).flex_signed
      (flexCell F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc) R independent
  simp only [ite_eq_right same,sub_zero]

theorem fold_sum_gap :
    (∑ c : Code B h, flexDelta F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc S) =
      ∑ d : Fin (h+1), foldGap F B d.val test hh fill k pad i j b A enc S := by
  simp only [fold_gap F B _ test hh fill k pad i j b A enc S independent]
  exact (Fold.sum_depth B j (fun c ↦
    flexDelta F c.profile (Fold.score test hh i c) hh fill k A pad i j b enc S)).symm

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Lend
