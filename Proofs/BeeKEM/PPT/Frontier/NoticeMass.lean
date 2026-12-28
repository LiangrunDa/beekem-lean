module

public import Proofs.BeeKEM.PPT.Frontier.NoticePoint

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels.Online
open Adaptive (Policy)
open Fold (bit)

variable {P : Suite} {m n q h : Nat} {I : Type}
    (f : (Wide.Slot q → P.PK) → I)
    (C : I → Policy m q) (depth : Nat) (test : I → Transcript (User m) → Bool)
    (hh : 0 < h) (fill : P.SK) (k : Nat) (pad : Bits n) (i j : Wide.Slot q) (b : Bool)
    (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)

variable [DecidableEq I] [Fintype I]

private theorem observe_sum (pos : ∀ d t, test d t = true → t.guess = true)
    (pool : Wide.Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (keys : Fin h → P.DK) :
    bit ((delivery f C depth test hh fill k pad i j b A enc).observe pool w aux vs keys) =
      ∑ d : I, bit ((Adaptive.flex (C d) depth (test d) hh fill k pad i j b
        (restrict f d A) enc).observe pool w aux vs keys) := by
  let ids := Function.update (Derived.tags w.1.1.1) j aux
  symm
  rw [Finset.sum_eq_single_of_mem (f ids) (Finset.mem_univ _)]
  · simp only [delivery, Adaptive.flex, restrict, ids, ite_true]
  intro d _ ne
  have disabled : restrict f d A ids = (fun _ ↦ .stop false) := ite_eq_right (Ne.symm ne)
  unfold ids at disabled
  simp only [Adaptive.flex, disabled]
  refine ite_eq_right fun hit ↦ ?_
  have ballot := (Bool.and_eq_true_iff.mp hit).2
  have guess := pos d _ (Bool.and_eq_true_iff.mp ballot).2
  exact Bool.false_ne_true guess

variable
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)

    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

private theorem rate_sum (pos : ∀ d t, test d t = true → t.guess = true)
    (J : Boundary.Source P (Plain.Reserve P n m q h) h (Wide.count m q h)) (cut : Nat) :
    J.flexProb (delivery f C depth test hh fill k pad i j b A enc) (Plain.supply S n m q h) cut =
      ∑ d : I, J.flexProb (Adaptive.flex (C d) depth (test d) hh fill k pad i j b
        (restrict f d A) enc) (Plain.supply S n m q h) cut := by
  let _ : Countable (FlexTrial P n m q h) := Common.Route.flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := Common.Route.flexMeas
  exact Adaptive.add_mass (Flex.samples (Plain.supply S n m q h) n h (Wide.count m q h))
    (fun w ↦ (delivery f C depth test hh fill k pad i j b A enc).run cut (J.load w))
    (fun d w ↦ (Adaptive.flex (C d) depth (test d) hh fill k pad i j b
      (restrict f d A) enc).run cut (J.load w))
    (fun _ ↦ observe_sum f C depth test hh fill k pad i j b A enc pos _ _ _ _ _)

theorem gap_sum (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (pos : ∀ d t, test d t = true → t.guess = true) :
    gap f C depth test hh fill k pad i j b A enc S =
      ∑ d : I, Adaptive.flexGap (C d) depth (test d) hh fill k pad i j b (restrict f d A) enc S := by
  let J := Fold.source (P := P) m n h j depth
  let R := Plain.supply S n m q h
  let D := delivery f C depth test hh fill k pad i j b A enc
  have merged : J.flexProb D R 0 - J.flexProb D R (min h J.depth) =
      gap f C depth test hh fill k pad i j b A enc S := J.flex_signed D R independent
  have rates := rate_sum f C depth test hh fill k pad i j b A enc S pos J
  rw [← merged, rates, rates, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact J.flex_signed (Adaptive.flex (C d) depth (test d) hh fill k pad i j b
    (restrict f d A) enc) R independent

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice
