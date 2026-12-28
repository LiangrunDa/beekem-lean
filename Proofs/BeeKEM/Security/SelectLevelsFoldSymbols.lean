module

public import Proofs.BeeKEM.Security.SelectLevelsFoldConditions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Encoder

variable (D : Encoder m q N) (hh : 0 < h) (k : Nat) (i : Slot q)
    (T : Finset (User N)) (t : Transcript (User m))

def used := (need hh i t ∪ avoid k i t).image fun c ↦ (D.label t c).1

def size := min (D.invert hh k i t).card (D.keep hh k i t).card

def weight := Cuts.Size.weight (D.invert hh k i t).card (D.keep hh k i t).card

theorem used_eq : D.used hh k i t = D.invert hh k i t ∪ D.keep hh k i t :=
  (all_labels ..).symm

theorem used_card (ok : D.consistent hh k i t) : (D.used hh k i t).card =
    (D.invert hh k i t).card + (D.keep hh k i t).card := by
  rw [D.used_eq,card_union_of_disjoint ok]

theorem used_le : (D.used hh k i t).card ≤ N+1 :=
  (card_le_univ _).trans (Fintype.card_fin _).le

theorem used_total : (D.used hh k i t).card ≤ Cuts.total hh k i t := by
  refine card_image_le.trans ((card_union_le _ _).trans ?_)
  rw [need,avoid,card_disjSum,card_disjSum,Cuts.total]
  omega

theorem used_bound (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : D.consistent hh k i t) : (D.used hh k i t).card ≤ q-1 :=
  (D.used_total hh k i t).trans ((Cuts.total_le run hit (D.full hh k i t run hit ok)).trans
    (Density.touched_bound run hit))

theorem choose_used (ok : D.consistent hh k i t) :
    D.cost hh k i t = (D.used hh k i t).card.choose (D.size hh k i t) := by
  rw [D.used_card hh k i t ok,cost,Separator.fee,size]
  rcases le_total (D.invert hh k i t).card (D.keep hh k i t).card with le|le
  · rw [min_eq_left le]
  rw [min_eq_right le,Nat.choose_symm_add]

theorem by_used (ok : D.consistent hh k i t) :
    D.cost hh k i t ≤ 2^(D.used hh k i t).card := by
  rw [D.choose_used hh k i t ok]
  exact Nat.choose_le_two_pow ..

theorem by_size (ok : D.consistent hh k i t) :
    D.cost hh k i t ≤ (N+1)^D.size hh k i t := by
  rw [D.choose_used hh k i t ok]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (D.used_le hh k i t) _)

theorem weigh :
    2^D.weight hh k i t ≤ D.cost hh k i t ∧ D.cost hh k i t ≤ 2^(4*D.weight hh k i t) :=
  Cuts.Size.weigh _ _

theorem by_weight (pos : 0 < L) (low : D.weight hh k i t ≤ Nat.log 2 L) :
    D.cost hh k i t ≤ L^4 := by
  refine (D.weigh hh k i t).2.trans ?_
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) low).trans
    (Nat.pow_log_le_self _ pos.ne')) _

def Small (r L : Nat) := D.consistent hh k i t ∧
  (D.size hh k i t ≤ r ∨ D.weight hh k i t ≤ Nat.log 2 L)

theorem cheap (pos : 0 < L) {r : Nat} (small : D.Small hh k i t r L) :
    D.cost hh k i t ≤ (N+1)^r + L^4 := by
  rcases small with ⟨ok,low|low⟩
  · exact ((D.by_size hh k i t ok).trans (Nat.pow_le_pow_right (Nat.succ_pos _) low)).trans
      (Nat.le_add_right _ _)
  exact (D.by_weight hh k i t pos low).trans (Nat.le_add_left _ _)

end Encoder

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
