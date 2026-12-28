module

public import Proofs.BeeKEM.Security.SelectLevelsBiasCopy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord value delta distance mem_delta radix)
open CoveringArray (Agrees)
open Cover (touched)
open Wallet

variable {L R d k : Nat} {i j : Slot q} {M : Mask m q} {t : Transcript (User m)}
    {v : CoveringArray.Row (Coord m q)} {u : Nat}

local notation "s" => serial m q

def cut (m u : Nat) (i : Slot q) := min u ((serial m q).place (.inr i))

theorem edits_used (ok : Lottery.Pins.Valid t.dag t.log k (patch i u v)) :
    edits (s) (cut m u i) k i t ⊆ used i t v := by
  intro a mem
  have both : (s).place a < (s).place (.inr i) ∧
      (a ∈ necessary i t ∨ a ∈ excluded k i t) := by
    rcases Finset.mem_union.mp mem with left|right
    · obtain ⟨ex,lt⟩ := Finset.mem_filter.mp left
      exact ⟨lt.trans_le (min_le_right _ _),.inr ex⟩
    have need := (Finset.mem_filter.mp right).1
    exact ⟨necessary_earlier need,.inl need⟩
  obtain ⟨early,forced⟩ := both
  have touch := Lottery.Pins.subset (rosterLeast_wallet ok.1 patch_active ok.2)
    (forced_position early forced)
  have ne : a ≠ .inr i := fun eq ↦ (ne_of_lt early) (congrArg (s).place eq)
  have change := unavoidable (s) (cut m u i) patch_active ok.1 ok.2 mem
  rw [mem_delta,center_value (s) _ ne,patch,cover_value early,flip,
    center_value (s) _ ne] at change
  refine Finset.mem_filter.mpr ⟨touch,?_⟩
  by_contra off
  simp only [cut,lt_min_iff,early,and_true,ite_eq_right off,ne_eq,not_true_eq_false] at change

theorem no_crossing (cheap : (used i t v).card ≤ R)
    (ok : Lottery.Pins.Valid t.dag t.log k (patch i u v)) :
    ¬ Blocked k i t ∧ ¬ Crossed (s) R k i t := by
  refine ⟨fun bad ↦ blocked_iff.mp bad (rosterLeast_wallet ok.1 patch_active ok.2),?_⟩
  intro many
  have le := (Finset.card_le_card (edits_used ok)).trans cheap
  rw [edits_card] at le
  exact (Cut.Pairs.le many (cut m u i)).not_gt (Nat.lt_succ_of_le le)

theorem fit_iff {T : CoveringArray.Table (Coord m q) L} (cover : Covers d R T)
    (small : (touched i t.log).card ≤ d*R) :
    (∃ a : Fin (radix m q), ∃ j, (used i t (T j)).card ≤ R ∧
        Lottery.Pins.Valid t.dag t.log k (patch i a.val (T j))) ↔
      ¬ Blocked k i t ∧ ¬ Crossed (s) R k i t := by
  constructor
  · rintro ⟨a,j,cheap,ok⟩
    exact no_crossing cheap ok
  rintro ⟨free,no⟩
  rw [crossed_iff] at no
  obtain ⟨a,le⟩ := not_forall.mp no
  obtain ⟨M,active,near,ok⟩ := (close_iff (s) a.val R).mpr ⟨free,not_lt.mp le⟩
  exact ⟨a,obtain_patch cover small active near ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
