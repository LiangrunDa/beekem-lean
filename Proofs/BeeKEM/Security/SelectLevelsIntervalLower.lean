module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalBudgets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

def support (M : Profile m q) (T : Finset (Coord m q)) := T.filter fun a ↦ 0 < level M a

theorem support_eq (h : Nat) (i : Slot q) (t : Transcript (User m)) (M : Profile m q) :
    support M (touched i t.log) = Replay.Nearby.edits i t (Replay.Nearby.blank m q h) M := by
  ext a
  rw [support,mem_filter,Retention.mem_edits,Nat.pos_iff_ne_zero]
  cases a <;> rfl

theorem volume_prod (M : Profile m q) (T : Finset (Coord m q)) :
    (∏ a ∈ T, max 1 (level M a)) = Lineage.volume T.toRight M := by
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
  have ini : (∏ x ∈ T.toLeft, max 1 (level M (.inl x))) = 1 :=
    prod_eq_one fun x _ ↦ max_eq_left (LeafChoice.bit_bound (M.initial x))
  rw [ini,one_mul]
  rfl

namespace Weight

variable (w)

theorem power_prod (M : Profile m q) (T : Finset (Coord m q)) :
    (∏ a ∈ T, if 0 < level M a then w.step+1 else 1) =
      (w.step+1)^(support M T).card := by
  rw [← prod_filter,prod_const]; rfl

theorem lower_power : (w.step+1)^(support M T).card ≤ w.lower M T := by
  rw [← w.power_prod,lower]
  apply prod_le_prod
  intro a _
  split
  · next high =>
    have := Nat.le_mul_of_pos_right w.step high
    have pos := w.base_pos
    unfold den
    omega
  exact w.den_pos _

theorem lower_volume : Lineage.volume T.toRight M ≤ w.lower M T := by
  rw [← volume_prod,lower]
  exact prod_le_prod fun a _ ↦ max_le (w.den_pos _) ((Nat.le_mul_of_pos_left _ w.step_pos).trans
    (Nat.le_add_left ..))

theorem lower_bound (base : w.base = 1) :
    w.lower M T ≤ (w.step+1)^(support M T).card * Lineage.volume T.toRight M := by
  rw [← w.power_prod,← volume_prod,← prod_mul_distrib,lower]
  apply prod_le_prod
  intro a _
  rw [den,base]
  by_cases high : 0 < level M a
  · rw [ite_eq_left high,max_eq_right high,add_mul,one_mul]
    omega
  simp [Nat.eq_zero_of_not_pos high]

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
