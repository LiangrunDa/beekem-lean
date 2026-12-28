module

public import Proofs.BeeKEM.PPT.Frontier.MovingAxisBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h L : Nat}

section

variable (F : Mask m q) (C : Policy m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable (fill : P.SK) (pad : Bits n)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

private theorem axis_split (b : Bool) :
    axisRate hh K e f k A i S (retained C test hh k i) b =
      ∑ y : Rows q, axisRate hh K e f k A i S
        (Fold.retained (C.mask y) (ballot C test k y) hh k i) b := by
  let u (y : Rows q) := Fold.retained (C.mask y) (ballot C test k y) hh k i (P := P)
  have eq : retained C test hh k i (P := P) = fun x t ↦ ∃ y, u y x t := by
    funext x t
    simp only [u, on_cell]
    exact propext ⟨fun yes ↦ ⟨_, yes, rfl⟩, fun ⟨_, yes, _⟩ ↦ yes⟩
  rw [eq]
  exact axis_union hh K e f k A i S u (fun x t l r hl hr ↦
    ((on_cell C test hh k i x t l).mp hl).2.symm.trans
      ((on_cell C test hh k i x t r).mp hr).2) b

private theorem axis_cells (b : Bool) :
    axisRate hh K e f k A i S (Fold.retained F test hh k i) b =
      ∑ c : Code F h, axisRate hh K e f k A i S (Fold.cell F test hh k i c) b := by
  have eq : Fold.retained F test hh k i (P := P) =
      fun x t ↦ ∃ c, Fold.cell F test hh k i c x t := by
    funext x t
    simp only [Fold.cell_iff]
    exact propext ⟨fun hit ↦ ⟨_, hit, rfl⟩, fun ⟨_, yes, _⟩ ↦ yes⟩
  rw [eq]
  apply axis_union
  intro x t r s l hit
  exact ((Fold.cell_iff _ _ _ _ _ _ _ _).mp l).2.symm.trans
    ((Fold.cell_iff _ _ _ _ _ _ _ _).mp hit).2

variable (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ t, test t = true → t.guess = true)

include v room pos

private theorem axis_origin (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (g : MapKey P n) (go : Matches g e f) :
    diff (axisRate hh K e f k A i S (Fold.retained F test hh k i)) =
      ∑ c : Code F h, diff (fun b ↦
        prob c.profile (Fold.score test hh i c) hh g fill k A pad i b S 0) := by
  have start (c : Code F h) (b : Bool) :
      axisRate hh K e f k A i S (Fold.cell F test hh k i c) b =
        prob c.profile (Fold.score test hh i c) hh g fill k A pad i b S 0 := by
    rw [← watched_first _ _ _ _ limit room _ _ _ _ _ _ go v b]
    unfold axisRate
    congr 1
    ext w
    exact (Fold.watched F test hh K e f k A i limit room pos c _ _).symm
  simp only [diff, axis_cells, Finset.sum_sub_distrib, start]

include independent

private theorem axis_flex (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) :
    diff (axisRate hh K e (Derived.transform enc decode) k A i S (retained C test hh k i)) =
      ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        flexGap C l.val test hh fill k pad i (Fin.castLE i.isLt a) b A enc S) := by
  rw [diff, axis_split, axis_split, ← Finset.sum_sub_distrib]
  simp only [flex_gap _ _ _ _ _ _ _ _ _ _ _ _ S independent]
  refine Eq.trans (Finset.sum_congr rfl (fun y _ ↦ ?_)) (transpose
    (fun y (a : Fin (i.val+1)) (l : Fin (h+1)) b ↦
      Fold.flexGap (C.mask y) l.val (ballot C test k y) hh fill k pad i
        (Fin.castLE i.isLt a) b A enc S))
  exact (axis_origin _ _ hh K e _ k A i fill pad S v room (positive C test k pos y)
    limit (derived enc) (derived_matches enc parse)).trans
      (Fold.flex_terms _ _ hh fill k pad i A enc S v independent uniformKey limit)

private theorem axis_raw (B : Player P n m) (limit : Game.QueryBound B (q+1)) :
    diff (axisRate hh K e Data.unchanged k (fun _ ↦ B) i S (retained C test hh k i)) =
      ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        rawGap C l.val test hh fill k pad i (Fin.castLE i.isLt a) b e B S) := by
  rw [diff, axis_split, axis_split, ← Finset.sum_sub_distrib]
  simp only [raw_gap _ _ _ _ _ _ _ _ _ _ _ _ S independent]
  refine Eq.trans (Finset.sum_congr rfl (fun y _ ↦ ?_)) (transpose
    (fun y (a : Fin (i.val+1)) (l : Fin (h+1)) b ↦
      Fold.rawGap (C.mask y) l.val (ballot C test k y) hh fill k pad i
        (Fin.castLE i.isLt a) b e B S))
  exact (axis_origin _ _ hh K e _ k (fun _ ↦ B) i fill pad S v room (positive C test k pos y)
    (fun _ ↦ limit) (plain e) (plain_matches e)).trans
      (Fold.raw_terms _ _ hh fill k pad i e B S v independent limit)

end

namespace Listing

variable (G : Listing m q L) (hh : 0 < h) (k : Nat) (K : Keys P) (e : P.SK ↪ Bits n)
    (fill : P.SK) (pad : Bits n)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : G.Positive) (i : Slot q)

include v independent room pos

theorem flex_axis (A : Derived.Tagged P n m q) (enc : P.DK → Bits n)
    (decode : Bits n → P.SK) (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) :
    diff (G.axis hh k i K e (Derived.transform enc decode) A S) =
      (G.expand h).flexSum hh fill k pad i S A enc := by
  rw [diff, axis, axis, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl (fun r _ ↦ ?_)) (G.sum_expand h (i.val+1)
    (fun M cut test a ↦ diff fun b ↦ flexGap M cut test hh fill k pad i
      (Fin.castLE i.isLt a) b A enc S))
  exact axis_flex _ _ hh K e k A i fill pad S v independent room (pos r)
    enc decode parse uniformKey limit

theorem raw_axis (B : Player P n m) (limit : Game.QueryBound B (q+1)) :
    diff (G.axis hh k i K e Data.unchanged (fun _ ↦ B) S) =
      (G.expand h).rawSum hh fill k pad i S B e := by
  rw [diff, axis, axis, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl (fun r _ ↦ ?_)) (G.sum_expand h (i.val+1)
    (fun M cut test a ↦ diff fun b ↦ rawGap M cut test hh fill k pad i
      (Fin.castLE i.isLt a) b e B S))
  exact axis_raw _ _ hh K e k i fill pad S v independent room (pos r) B limit

end Listing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive
