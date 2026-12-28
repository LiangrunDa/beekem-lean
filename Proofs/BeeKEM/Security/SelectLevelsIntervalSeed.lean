module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalRate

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

def bounds (c : Seed m q h) (M : Profile m q) (T : Finset (Coord m q)) :=
  ∀ a ∈ T, level M a ≤ want c a

theorem cap_le (hh : 0 < h) (c : Seed m q h) (a : Coord m q) : want c a ≤ h := by
  cases a with
  | inl x => exact (LeafChoice.bit_bound (c.1 x)).trans hh
  | inr j => exact Nat.le_of_lt_succ (c.2 j).isLt

namespace Weight

variable (w)

def seed (c : Seed m q h) (y : Fin (w.size h)) : Seed m q h :=
  (fun x ↦ decide (0 < w.draw (h := h) (want c (.inl x)) y),
    fun j ↦ ⟨w.draw (h := h) (c.2 j).val y,(w.draw_cap y _).trans_lt (c.2 j).isLt⟩)

theorem want_seed (c : Seed m q h) (y : Fin (w.size h)) (a : Coord m q) :
    want (w.seed c y) a = w.draw (h := h) (want c a) y := by
  cases a with
  | inr j => rfl
  | inl x =>
    have le : w.draw (h := h) (want c (.inl x)) y ≤ 1 :=
      (w.draw_cap y _).trans (LeafChoice.bit_bound (c.1 x))
    change (decide (0 < w.draw (h := h) (want c (.inl x)) y)).toNat = _
    by_cases pos : 0 < w.draw (h := h) (want c (.inl x)) y
    · rw [decide_eq_true pos,Bool.toNat_true]
      omega
    rw [decide_eq_false pos,Bool.toNat_false]
    omega

theorem hits_eq (c : Seed m q h) (M N : Profile m q) (a : Coord m q) :
    hits (w.seed c) M N a = w.band h (want c a) (level M a) (level N a) := by
  ext y
  simp only [hits,band,mem_filter,w.want_seed]

def cost (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :=
  ∏ a ∈ T, w.denom (want c a) (level M a) (level N a)

def credit (c : Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :=
  ∏ a ∈ T, w.num (want c a) (level M a) (level N a)

theorem cost_pos : 0 < w.cost c M N T :=
  prod_pos fun _ _ ↦ w.denom_pos ..

theorem credit_pos (le : Contains N M) : 0 < w.credit c M N T :=
  prod_pos fun a _ ↦ w.num_pos _ (Retention.level_le le a)

theorem product_rate (hh : 0 < h) (le : Contains N M) (fits : bounds c M T) :
    (∏ a ∈ T, (hits (w.seed c) M N a).card) * w.cost c M N T =
      (w.size h)^T.card * w.credit c M N T := by
  rw [cost,credit,← prod_mul_distrib,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro a mem
  rw [w.hits_eq]
  exact w.band_rate (cap_le hh c a) (fits a mem) (Retention.level_le le a)

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
