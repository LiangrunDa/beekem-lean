module

public import Proofs.BeeKEM.PPT.Frontier.FairTouched
public import Proofs.BeeKEM.PPT.Frontier.FairCount

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FairRows

open IdealSecret Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window Phase.Learning
open Neighborhood (Coord value)
open Pack (Labeling)
open Lottery.AddressSampler (rank)

variable {M Q k : Nat} {t : Transcript (User M)}

def forced (Q k : Nat) (t : Transcript (User M)) : Finset (Fin (width M Q)) :=
  (Finset.univ.filter fun c : Coord M Q ↦
    value (Common.least Q (Common.all M) t) c = true ∨ Labeling.permitted k t c = false).image
      finSumFinEquiv

theorem mem_forced {c : Coord M Q} :
    finSumFinEquiv c ∈ forced Q k t ↔
      value (Common.least Q (Common.all M) t) c = true ∨ Labeling.permitted k t c = false := by
  simp [forced]

theorem forced_subset_touched (Q k : Nat) (t : Transcript (User M)) :
    forced Q k t ⊆ touched Q t.log := by
  intro i hi
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
  rcases (Finset.mem_filter.mp hc).2 with need | blocked
  · cases c with
    | inl x =>
      obtain ⟨_,_,j,_,leaf⟩ := Common.least_initial.mp need
      exact touched_initial j x leaf
    | inr j =>
      obtain ⟨a,hit,path⟩ := Common.least_row.mp need
      rcases path.cases_tail with rfl | ⟨_,_,edge⟩
      · obtain ⟨x,up⟩ := hit.2
        exact touched_update _ x up
      · obtain ⟨_,x,_,_,_,up,_⟩ := edge.required
        exact touched_update _ x up
  · rw [← Bool.not_eq_true] at blocked
    cases c with
    | inl x =>
      rw [Labeling.permitted_initial] at blocked
      push Not at blocked
      obtain ⟨s,leak,_⟩ := blocked
      exact touched_compromise Q x s leak
    | inr j =>
      rw [Labeling.permitted_row] at blocked
      push Not at blocked
      obtain ⟨x,_,_,_,up,_⟩ := blocked
      exact touched_update j x up

theorem forced_le (Q k : Nat) (t : Transcript (User M)) :
    (forced Q k t).card ≤ t.log.length :=
  (Finset.card_le_card (forced_subset_touched Q k t)).trans (touched_le Q t.log)

theorem value_flags (w : Bits (width M Q)) (c : Coord M Q) :
    value (flags M Q w) c = w (finSumFinEquiv c) := by
  cases c <;> rfl

theorem between_forced {w : Bits (width M Q)}
    (clear : Common.clear Q (Common.all M) k t = true)
    (agree : ∀ i ∈ forced Q k t, w i = encode (Common.least Q (Common.all M) t) i) :
    BatchFit.Prune.Between (Phase.Traffic.Checkpoints.every M Q) k (table M Q w) 0 t := by
  let R := Common.least Q (Common.all M) t
  have valid : ValidMask (Common.all M) k t R :=
    Common.exists_valid_iff_least.mp (Common.clear_iff.mp clear)
  have same (c : Coord M Q)
      (hc : value R c = true ∨ Labeling.permitted k t c = false) :
      value (flags M Q w) c = value R c := by
    have read := value_flags (encode R) c
    rw [flags_encode] at read
    exact (value_flags w c).trans ((agree _ (mem_forced.mpr hc)).trans read.symm)
  refine ⟨fun x hx ↦ (same (.inl x) (.inl hx)).trans hx,
    fun j hj ↦ (same (.inr j) (.inl hj)).trans hj, ?_⟩
  change (flags M Q w).OutsideWallet t.log k
  rw [Labeling.wallet_iff_permitted]
  intro c mark
  by_contra off
  have on := (same c (.inr (Bool.eq_false_iff.mpr off))).symm.trans mark
  exact off (Labeling.wallet_iff_permitted.mp valid.2.2 c on)

theorem dense_forced {m q r : Nat → Nat} {z : Nat} (j : Fin (Phase.Private.count r z)) (k : Nat)
    (t : Transcript (User (m z))) (re : Replayed t)
    (clear : Common.clear (q z) (Common.all (m z)) k t = true) :
    Lottery.Retry.Dense (2^(forced (q z) k t).card) ((sampler m q r).probe z j k t) := by
  refine dense _ _ (encode (Common.least (q z) (Common.all (m z)) t)) ?_
  intro w agree
  apply ((sampler m q r).probe_iff z j k t _).mpr
  apply Book.register re
  refine ⟨0, ?_⟩
  simp only [sampler, Equiv.symm_apply_apply]
  exact between_forced clear agree

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FairRows
