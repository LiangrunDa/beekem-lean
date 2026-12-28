module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalFlat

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

open Strata (flat)
open TracePlan (volume)

noncomputable def load (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let M := required hh i t
  let T := touched i t.log
  pressure (flat m q (cap h M T)) (roof (Evidence.byLog q h k t) M) T

noncomputable def fee (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (pivot (load hh k i t) (TracePlan.count hh i t) + 2)^(TracePlan.count hh i t) * volume hh i t

theorem fee_eq (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :
    fee hh k i t =
      bill (flat m q (cap h (required hh i t) (touched i t.log))) (required hh i t)
        (roof (Evidence.byLog q h k t) (required hh i t)) (touched i t.log) := by
  rw [bill,choice,support_eq h]
  rfl

theorem fee_iff (hh : 0 < h) :
    fee hh k i t ≤ B ↔ ∃ l : Fin (h+1),
      bounds (flat m q l) (required hh i t) (touched i t.log) ∧
      bill (flat m q l) (required hh i t)
        (roof (Evidence.byLog q h k t) (required hh i t)) (touched i t.log) ≤ B := by
  rw [fee_eq,flat_iff (TracePlan.required_cap hh i t)]

theorem payable (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (ok : fee hh k i t ≤ B) (R : Nat) :
    ∃ l : Fin (h+1), Affordable (flat m q l) B k R i t := by
  obtain ⟨l,fits,cheap⟩ := (fee_iff hh).mp ok
  exact ⟨l,_,_,Retention.mandatory hh top,by simp,fits,cheap⟩

theorem serve (top : (Evidence.byLog q h k t).optimal.keep i = h)
    (pos : 0 < B) (ok : fee hh k i t ≤ B) (R : Nat) :
    Near (book hh (flat m q) B pos) k R i t :=
  book_covers hh (flat m q) _ _ _ _ _ _ (payable top ok R)

theorem fee_bound (few : TracePlan.count hh i t ≤ r) {V : Nat} (vol : volume hh i t ≤ V)
    (lim : load hh k i t ≤ (b : ℝ) * (TracePlan.count hh i t + 1 : ℝ)) :
    fee hh k i t ≤ (b+2)^r * V := by
  have step : pivot (load hh k i t) (TracePlan.count hh i t) ≤ b :=
    Nat.floor_le_of_le ((div_le_iff₀ (by positivity)).mpr lim)
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.add_le_add_right step 2) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) few)) vol

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
