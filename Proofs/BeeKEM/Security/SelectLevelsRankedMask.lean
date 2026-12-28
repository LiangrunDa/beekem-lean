module

public import Proofs.BeeKEM.Security.SelectLevelsRankedCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

variable {R B d L : Nat} {T : CoveringArray.Table (Coord m q) L}
    {i : Slot q} {t : Transcript (User m)} {M : Profile m q}

def rows (i : Slot q) (R : Nat) (v : Coord m q → Bool) :=
  let s := (Iio i).filter fun j ↦ v (.inr j) = true
  if s.card ≤ R then s else ∅

theorem rows_le (i : Slot q) (R : Nat) (v : Coord m q → Bool) :
    (rows i R v).card ≤ R := by
  unfold rows
  dsimp only
  split
  · assumption
  simp

theorem row_mask (mask : Biased.Covers d R T) (len : i.val ≤ d*R)
    (s : Finset (Slot q)) (sub : s ⊆ Iio i) (small : s.card ≤ R) :
    ∃ a, rows i R (T a) = s := by
  let U : Finset (Coord m q) := (Iio i).image Sum.inr
  let V : Finset (Coord m q) := s.image Sum.inr
  let v := fun j ↦ decide (j ∈ V)
  have rare : (U.filter fun j ↦ v j = true).card ≤ R := by
    have contained : (U.filter fun j ↦ v j = true) ⊆ V :=
      fun j hj ↦ of_decide_eq_true (mem_filter.mp hj).2
    exact (card_le_card contained).trans (card_image_le.trans small)
  have few : U.card ≤ d*R :=
    card_image_le.trans ((Fin.card_Iio i).le.trans len)
  obtain ⟨a,agree,_⟩ := mask.pattern U v rare few
  have eq : ((Iio i).filter fun j ↦ T a (.inr j) = true) = s := by
    ext j
    rw [mem_filter]
    by_cases mem : j ∈ Iio i
    · have e := agree (.inr j) (mem_image_of_mem _ mem)
      simp [e,v,V,mem]
    exact iff_of_false (fun h ↦ mem h.1) (fun h ↦ mem (sub h))
  exact ⟨a,by simp only [rows,eq,ite_eq_left small]⟩

noncomputable def listings (h : Nat) (pos : 0 < B) (i : Slot q) (R : Nat) (v : Coord m q → Bool) :=
  Classical.choose (listing _ h pos (rows_le i R v))

theorem listed (h : Nat) (pos : 0 < B) (i : Slot q) (R : Nat) (v : Coord m q → Bool) :
    Lists (rows i R v) B (listings h pos i R v) :=
  Classical.choose_spec (listing _ h pos (rows_le i R v))

theorem reach (pos : 0 < B) (mask : Biased.Covers d R T) (len : i.val ≤ d*R)
    (c : Code m q h) (cap : ∀ j, M.keep j ≤ h) (few : (touched i t.log).card ≤ d*R)
    (small : (edits i t c.base M).card ≤ R) (paid : c.cost i t M ≤ B) :
    ∃ a b u, Agrees (touched i t.log) M (c.decode (T a) (listings h pos i R (T b) u)) := by
  obtain ⟨a,yes,_⟩ := mask.pattern (touched i t.log) (different c.base M) small few
  let s := (edits i t c.base M).toRight
  have sub : s ⊆ Iio i :=
    fun j hj ↦ mem_Iio.mpr (before (t := t) (mem_filter.mp (mem_toRight.mp hj)).1)
  obtain ⟨b,eq⟩ := row_mask mask len s sub (card_toRight_le.trans small)
  obtain ⟨u,choice⟩ := (listed h pos i R (T b)).all (c.codeword i t M)
    ((c.exact_charge i t M).le.trans paid) (by rw [eq]; exact c.outside i t M cap)
  exact ⟨a,b,u,by rw [choice]; exact c.agrees i t M cap yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
