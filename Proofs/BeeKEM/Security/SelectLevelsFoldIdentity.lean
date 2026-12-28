module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPartition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Phase.Private.Single

variable (C : Policy m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable (fill : P.SK) (pad : Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (v : Two.Consistent S K) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ t, test t = true → t.guess = true)
    (d : Target.Choice m q)

include v independent room pos

theorem flex_exact (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (before : ∀ tags, Target.Before d (A tags)) :
    let i := d.2.2.1
    diff (Groups.originalRate hh K e (Derived.transform enc decode) k A S (retained C test hh k i)) =
      ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        flexGap C l.val test hh fill k pad i (Fin.castLE i.isLt a) b A enc S) := by
  intro i
  rw [diff,split,split,← Finset.sum_sub_distrib]
  simp only [flex_gap _ _ _ _ _ _ _ _ _ _ _ _ S independent]
  refine Eq.trans (Finset.sum_congr rfl (fun y _ ↦ ?_)) (transpose
    (fun y (a : Fin (i.val+1)) (l : Fin (h+1)) b ↦
      Fold.flexGap (C.mask y) l.val (ballot C test k y) hh fill k pad i
        (Fin.castLE i.isLt a) b A enc S))
  exact Fold.flex_exact _ _ hh K e k A fill pad S v independent room
    (positive C test k pos y) d enc decode parse uniformKey limit before

theorem raw_exact (B : Player P n m) (limit : Game.QueryBound B (q+1))
    (before : Target.Before d B) :
    let i := d.2.2.1
    diff (Groups.originalRate hh K e Data.unchanged k (fun _ ↦ B) S (retained C test hh k i)) =
      ∑ a : Fin (i.val+1), ∑ l : Fin (h+1), diff (fun b ↦
        rawGap C l.val test hh fill k pad i (Fin.castLE i.isLt a) b e B S) := by
  intro i
  rw [diff,split,split,← Finset.sum_sub_distrib]
  simp only [raw_gap _ _ _ _ _ _ _ _ _ _ _ _ S independent]
  refine Eq.trans (Finset.sum_congr rfl (fun y _ ↦ ?_)) (transpose
    (fun y (a : Fin (i.val+1)) (l : Fin (h+1)) b ↦
      Fold.rawGap (C.mask y) l.val (ballot C test k y) hh fill k pad i
        (Fin.castLE i.isLt a) b e B S))
  exact Fold.raw_exact _ _ hh K e k fill pad S v independent room
    (positive C test k pos y) d B limit before

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
