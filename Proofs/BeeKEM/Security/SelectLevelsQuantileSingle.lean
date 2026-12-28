module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileGate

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

namespace Weight

variable (w)

abbrev Space (m q h : Nat) := Coord m q → Fin (w.size h)

theorem band_zero (base : w.base = 1) {d u : Nat} (cap : d ≤ h) :
    ((w.band h d 0 u).card : ℝ) * (w.penalty d u + 1) = Fintype.card (Fin (w.size h)) := by
  have rate := w.band_rate cap (Nat.zero_le d) (Nat.zero_le u)
  have eq : w.ratio d 0 u = w.penalty d u + 1 := by
    rw [w.factor base d (Nat.zero_le u)]
    simp only [den,base,mul_zero,add_zero,Nat.cast_one,one_mul,narrow,Nat.sub_zero,
      Nat.cast_add,div_self (show (u : ℝ) + 1 ≠ 0 by positivity),ite_self,mul_one]
  rw [← eq,ratio,← mul_div_assoc,div_eq_iff (show (w.num d 0 u : ℝ) ≠ 0 from
    ne_of_gt (by exact_mod_cast w.num_pos d (Nat.zero_le u))),Fintype.card_fin]
  exact_mod_cast rate

variable {w} {D : Finset (w.Space m q h)}

theorem frequent_lower (hh : 0 < h) (base : w.base = 1)
    (ok : Fintype.card (w.Space m q h) ≤ B * D.card) (fits : bounds c M T)
    (freq : ∀ a ∈ T, 7 * D.card ≤ 8 * (D.filter fun u ↦
      level M a ≤ want (sample (w.seed c) u) a).card) :
    w.lower M T ≤ B^8 := by
  let : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  refine Average.frequent T ok (fun a ↦ w.above h (want c a) (level M a))
    (fun a ↦ w.den (level M a)) (fun _ _ ↦ w.den_pos _) ?_ ?_
  · intro a ha
    rw [w.above_card h (fits a ha),w.tail_eq ((fits a ha).trans (cap_le hh c a)),
      base,mul_one,Fintype.card_fin]
  intro a ha
  simpa only [above,mem_filter,mem_univ,true_and,want_sample,w.want_seed] using freq a ha

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
