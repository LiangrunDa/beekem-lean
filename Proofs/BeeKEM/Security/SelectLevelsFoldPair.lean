module

public import Proofs.BeeKEM.Security.SelectLevelsFoldGap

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
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (g : MapKey P n)

omit [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins] in
theorem zero (c : Code F h) (low : c.profile.keep i ≠ h) (s : Nat) :
    prob c.profile (score test hh i c) hh g fill k A pad i b S s = 0 := by
  simp [prob,full,execute,score,low]

theorem equal_last (c : Code F h) (limit : ∀ z, Game.QueryBound (A z) (q+1)) :
    prob c.profile (score test hh i c) hh g fill k A pad i true S (i.val+1) =
      prob c.profile (score test hh i c) hh g fill k A pad i false S (i.val+1) := by
  by_cases high : c.profile.keep i = h
  · exact last _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self _) high.ge limit
  exact (zero F test hh fill k pad i true A S g c high _).trans
    (zero F test hh fill k pad i false A S g c high _).symm

variable {K : Keys P} (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v independent

theorem flex_pair (c : Code F h) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ z, Game.QueryBound (A z) (q+1)) :
    diff (fun b ↦ prob c.profile (score test hh i c) hh (derived enc) fill k A pad i b S 0) =
      ∑ a : Fin (i.val+1), diff (fun b ↦
        flexDelta c.profile (score test hh i c) hh fill k A pad i (Fin.castLE i.isLt a) b enc S) := by
  have tel := fun b ↦ flex_telescope c.profile (score test hh i c) hh fill k A pad i b enc
    v independent uniformKey (i.val+1) i.isLt
  simp only [diff,Finset.sum_sub_distrib,← tel]
  rw [equal_last F test hh fill k pad i A S (derived enc) c limit]
  ring

theorem flex_terms (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ z, Game.QueryBound (A z) (q+1)) :
    (∑ c : Code F h, diff (fun b ↦ prob c.profile (score test hh i c) hh (derived enc) fill k A pad i b S 0)) =
      ∑ a : Fin (i.val+1), ∑ d : Fin (h+1), diff (fun b ↦
        flexGap F d.val test hh fill k pad i (Fin.castLE i.isLt a) b A enc S) := by
  simp_rw [flex_pair F test hh fill k pad i A enc S v independent _ uniformKey limit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [diff,Finset.sum_sub_distrib,flex_sum_gap F test hh fill k pad i _ _ A enc S independent]

theorem raw_pair (c : Code F h) (limit : Game.QueryBound B (q+1)) :
    diff (fun b ↦ prob c.profile (score test hh i c) hh (plain e) fill k (fun _ ↦ B) pad i b S 0) =
      ∑ a : Fin (i.val+1), diff (fun b ↦
        rawDelta c.profile (score test hh i c) hh e fill k B pad i (Fin.castLE i.isLt a) b S) := by
  have tel := fun b ↦ raw_telescope c.profile (score test hh i c) hh e fill k B pad i b
    v independent (i.val+1) i.isLt
  simp only [diff,Finset.sum_sub_distrib,← tel]
  rw [equal_last F test hh fill k pad i (fun _ ↦ B) S (plain e) c (fun _ ↦ limit)]
  ring

theorem raw_terms (limit : Game.QueryBound B (q+1)) :
    (∑ c : Code F h, diff (fun b ↦ prob c.profile (score test hh i c) hh (plain e) fill k (fun _ ↦ B) pad i b S 0)) =
      ∑ a : Fin (i.val+1), ∑ d : Fin (h+1), diff (fun b ↦
        rawGap F d.val test hh fill k pad i (Fin.castLE i.isLt a) b e B S) := by
  simp_rw [raw_pair F test hh fill k pad i e B S v independent _ limit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [diff,Finset.sum_sub_distrib,raw_sum_gap F test hh fill k pad i _ _ e B S independent]

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
