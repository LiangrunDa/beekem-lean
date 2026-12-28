module

public import Proofs.BeeKEM.Security.FrontierAudience
public import Proofs.BeeKEM.Security.FrontierSerial
public import Proofs.BeeKEM.Security.FrontierLag

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan Accounting

variable {m q h k d : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}

theorem count_reads {U : Type} (qs : List (Query U)) :
    qs.countP delivery + (qs.filter fun r ↦ !delivery r).countP readOnly =
      qs.countP readOnly := by
  rw [List.countP_filter]
  induction qs with
  | nil => rfl
  | cons r qs ih =>
    cases r <;> simp only [List.countP_cons,delivery,readOnly,Bool.not_true,Bool.not_false,
      Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_false,ite_true] at ih ⊢ <;> omega

theorem count_audience (t : Transcript (User m)) : (audience t).card ≤ t.log.countP delivery := by
  unfold audience
  apply List.toFinset_card_le _ |>.trans
  generalize t.log = qs
  induction qs with
  | nil => exact le_rfl
  | cons r qs ih =>
    cases r <;> simp only [List.filterMap_cons,List.countP_cons,delivery,
      Bool.false_eq_true,ite_false,ite_true,add_zero,List.length_cons] <;> omega

variable (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)

include hit in
theorem minimum_reads {b : User m} {s : View} (leak : Query.compromise b s ∈ t.log) :
    t.log.countP delivery + 2 ≤ t.log.countP readOnly := by
  obtain ⟨_,_,ask⟩ := hit.2.1
  rw [← count_reads]
  exact Nat.add_le_add_left (Accounting.two (List.mem_filter.mpr ⟨ask,rfl⟩)
    (List.mem_filter.mpr ⟨leak,rfl⟩)) _

include run

theorem invite_delivery (back : laterInvite t) : 1 ≤ t.log.countP delivery := by
  by_contra! small
  have no := List.countP_eq_zero.mp (Nat.lt_one_iff.mp small)
  obtain ⟨_,v,log,_,who,_⟩ := solo run (fun a c x mem ↦ no _ mem rfl)
  obtain ⟨b,a,j,l,pos,lt,up,add⟩ := back
  obtain ⟨hj,_,sent⟩ := update_of_log log pos up
  have hl := ((log.records _ (pos.trans lt) _).mp (Roster.add_log.mpr add)).1
  apply (invitation hl ((log.add_iff hl).mp ⟨a,add⟩)).1
  rw [who l hl,← who j hj,sent]
  rfl

def timing (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (2 ≤ t.log.countP delivery ∧ ¬ LocalPeers i t) ∨
    (laterInvite t ∧ Renewal.Discrepancy k i t ∧ 1 ≤ t.log.countP delivery ∧
      (2 ≤ t.log.countP delivery ∨ 6 + t.log.countP readOnly ≤ q))

def wide (p : 0 < h) (d : Nat) (i : Slot q) (t : Transcript (User m)) :=
  2*d + 3 ≤ q ∧ d < allowance p i t ∧ (¬ LocalPeers i t ∨ d+1 < (members i t).card)

def difficult (p : 0 < h) (d k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  9 ≤ q ∧ extra d i t ∧ (timing k i t ∨ wide p d i t)

include hit

theorem timing_of_denied (pos : 0 < k) (bad : ¬ Cuts.Full p k i t)
    (clear : ¬ Unseen i t) : timing k i t := by
  by_cases vis : LocalPeers i t
  · have fail : ¬ InitialClear k i t := fun yes ↦ bad ((run.local_full hit vis).mpr yes)
    have clash := ((Renewal.initial_iff run pos hit).mp fail).resolve_left clear
    have back := invite run hit clash
    refine .inr ⟨back,clash,invite_delivery run back,?_⟩
    by_cases two : 2 ≤ t.log.countP delivery
    · exact .inl two
    obtain ⟨b,_,s,leak,lit,_,lag|excess⟩ := clash
    · exact .inr (lag_budget run hit leak lit lag)
    obtain ⟨j,hj,up,_,l,hl,lt,a,add⟩ :=
      (Renewal.missing_pair run (run.log.toActual.snapshot leak)).mp excess.missing
    exact (inbox_no_return run (by omega) leak j hj up l hl lt a add).elim
  exact .inl ⟨by_contra fun few ↦ vis (serial run hit.2.2 (by omega)).localPeers,vis⟩

theorem denied_nine (pos : 0 < k) (bad : ¬ Cuts.Full p k i t)
    (clear : ¬ Unseen i t) : difficult p d k i t := by
  have gap := timing_of_denied run hit pos bad clear
  have detail := denied (d := d) run hit pos bad clear
  refine ⟨?_,detail,.inl gap⟩
  have clash : ∃ a, a ∈ chosen (required p i t) ∧ a ∈ Exposure.revealed q k t := by
    rw [Cuts.Full,TracePlan.full_iff p,and_iff_right (run.ready hit),SharedRows.free_iff] at bad
    exact not_disjoint_iff.mp bad
  obtain ⟨_,_,on⟩ := clash
  obtain ⟨_,_,leak,_⟩ := Exposure.mem_revealed.mp on
  have low := minimum_reads hit leak
  have charge := detail.2.1
  rcases gap with ⟨_,_⟩|⟨_,_,_,_|_⟩ <;> omega

theorem expensive_nine (d₀ : 3 ≤ d) (full : Cuts.Full p k i t)
    (high : (q+1)^d < Cuts.price p k i t) : difficult p d k i t := by
  have need : d < Cuts.edits p k i t :=
    lt_of_not_ge fun low ↦ high.not_ge ((Cuts.edits_bound run hit full).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) low))
  have many := (Cuts.total_le run hit full).trans (Density.touched_bound run hit)
  unfold Cuts.edits at need
  unfold Cuts.total at many
  have lower : 2*d + 3 ≤ q := by omega
  refine ⟨by omega,expensive run hit d₀ full high,.inr ⟨lower,lt_of_not_ge
    (fun low ↦ high.not_ge (price_le run hit full low)),?_⟩⟩
  refine or_iff_not_imp_left.mpr fun localVis ↦ lt_of_not_ge fun narrow ↦ ?_
  have vis := not_not.mp localVis
  exact high.not_ge ((Cuts.local_light run hit vis narrow).mpr ((run.local_full hit vis).mp full)).2

theorem nine (pos : 0 < k) (few : q ≤ 8) :
    (Cuts.Full p k i t ∧ Cuts.price p k i t ≤ (q+1)^3) ↔ ¬ Unseen i t := by
  refine ⟨fun ok dark ↦ cold_denied run hit pos dark ok.1,fun clear ↦ ?_⟩
  have full : Cuts.Full p k i t := by
    by_contra fail
    exact (Nat.not_succ_le_self 8) ((denied_nine (d := 3) run hit pos fail clear).1.trans few)
  exact ⟨full,le_of_not_gt fun high ↦ (Nat.not_succ_le_self 8)
    ((expensive_nine run hit le_rfl full high).1.trans few)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
