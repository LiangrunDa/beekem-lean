module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileSingle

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

variable {w} {D : Finset (w.Space m q h)}

theorem gated_upper (hh : 0 < h) (base : w.base = 1)
    (rank : Coord m q → Nat) (Q : Coord m q → Finset (w.Space m q h))
    (ok : Fintype.card (w.Space m q h) ≤ B * D.card)
    (past : ∀ a ∈ T, ∀ b ∈ T, rank a ≤ rank b →
      ∀ u v, Function.update u b v ∈ Q a ↔ u ∈ Q a)
    (force : ∀ a ∈ T, ∀ u ∈ D, u ∈ Q a → want (sample (w.seed c) u) a ≤ level N a)
    (often : ∀ a ∈ T, D.card ≤ 8 * (D.filter fun u ↦ u ∈ Q a).card) :
    Real.exp (w.upper c N T / 2) ≤ (B : ℝ)^8 := by
  let : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  refine Average.gated rank T ok Q (fun a ↦ w.band h (want c a) 0 (level N a))
    (fun a ↦ w.penalty (want c a) (level N a)) (fun a _ ↦ w.penalty_bounds ..)
    (fun a _ ↦ w.band_zero base (cap_le hh c a)) past ?_ often
  intro a ha u mem yes
  exact mem_filter.mpr ⟨mem_univ _,Nat.zero_le _,by
    simpa only [want_sample,w.want_seed] using force a ha u mem yes⟩

theorem price_bound (low : w.lower M T ≤ B^8)
    (high : Real.exp (w.upper c N T / 2) ≤ (B : ℝ)^8) :
    w.price c M N T ≤ (B : ℝ)^16 := by
  rw [price,show (16 : Nat) = 8+8 by rfl,pow_add]
  exact mul_le_mul (by exact_mod_cast low) high (Real.exp_pos _).le (by positivity)

theorem fits_bound (base : w.base = 1) (le : Contains N M) (fits : bounds c M T)
    (price : w.price c M N T ≤ (B : ℝ)^16) : w.Fits c M N T (B^32) := by
  refine ⟨fits,(w.exact_iff le).mp ?_⟩
  rw [Nat.cast_pow,show (32 : Nat) = 16*2 by rfl,pow_mul]
  refine (w.sandwich base le).2.trans (pow_le_pow_left₀ ?_ price _)
  unfold Weight.price
  positivity

end Weight

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
