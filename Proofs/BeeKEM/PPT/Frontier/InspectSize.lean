module

public import Proofs.BeeKEM.PPT.Frontier.InspectReach
public import Proofs.BeeKEM.PPT.Frontier.LedgerSize
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TreeStack (size_pair size_unary)
open IdealSecret (Bits)

def entryBudget (M Q : Nat) :=
  pairBudget 7 (pairBudget M (pairBudget M (Q+2 + viewBudget Q)))

def logBudget (M Q : Nat) := listBudget (Q+1) (entryBudget M Q)

theorem logBudget_mono {m q : Nat} (hm : M ≤ m) (hq : Q ≤ q) :
    logBudget M Q ≤ logBudget m q := by
  unfold logBudget entryBudget pairBudget viewBudget listBudget
  gcongr

@[fun_prop] theorem logBudget_time {m q : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun arg ↦ logBudget (m arg) (q arg)) enc encUnary := by
  unfold logBudget entryBudget pairBudget viewBudget listBudget
  fun_prop

theorem entryBudget_le {Y X : Type} (req : Request (User M)) (a : Answer Y X)
    (op : a.op ≤ Q+2) (snap : ∀ x, req = .compromise x → ∀ i ∈ a.seen, i < Q+2) :
    (queryCode (req.record a)).length ≤ entryBudget M Q := by
  cases req <;> simp only [Request.record, queryCode, entryBudget, size_pair, size_unary,
    List.length_nil, pairBudget]
  all_goals first | omega | have h := viewBudget_le (snap _ rfl); omega

section One
variable {D : Suite} {d h n : Nat} {st : Public.State (User M) D}

theorem Within.op (ok : Within d st.1) (le : d ≤ Q+1)
    (I : Public.Inputs (User M) D) (k : Nat) (req : Request (User M)) :
    (I.plain k st req).op ≤ Q+2 := by
  rcases st with ⟨_ | grp, used⟩
  · cases req with
    | create u xs => cases xs <;> exact Nat.zero_le _
    | _ => exact Nat.zero_le _
  · have rank : grp.rank ≤ Q+2 := (ok grp rfl).1.trans (Nat.succ_le_succ le)
    cases req with
    | challenge u c | reveal u c =>
      change (grp.index u c).getD 0 ≤ Q+2
      cases hit : grp.index u c with
      | none => exact Nat.zero_le _
      | some i => exact (seen_bound Q grp rank i (event_limits hit).1).le
    | add u x | remove u x | update u =>
      simp only [Public.Inputs.plain, Public.Inputs.process]
      split
      · exact rank
      · exact Nat.zero_le _
    | deliver u c x =>
      change (grp.deliver u c x).op ≤ Q+2
      unfold Public.Group.deliver
      split
      · exact Nat.zero_le _
      · split
        · split
          · exact (seen_bound Q grp rank _ (by assumption)).le
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    | create u xs => cases xs <;> exact Nat.zero_le _
    | compromise => exact Nat.zero_le _

theorem Within.snap (ok : Within d st.1) (le : d ≤ Q+1)
    (I : Public.Inputs (User M) D) (k : Nat) (x : User M) :
    ∀ i ∈ (I.plain k st (.compromise x)).seen, i < Q+2 := by
  rcases st with ⟨_ | grp, used⟩
  · exact fun i hi ↦ False.elim (Finset.notMem_empty i hi)
  · exact inbox_bound Q grp ((ok grp rfl).1.trans (Nat.succ_le_succ le)) x

theorem Within.entry (ok : Within d st.1) (le : d ≤ Q+1)
    (R : Mask M Q) (hh : 0 < h) (fill : D.SK) (bk : Select.Book D)
    (C : Wide.Meter.Cache D M Q h) (limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) D → Bits n) (k : Nat) (req : Request (User M)) :
    (queryCode (req.record (hostCall (Guarded.session R hh fill bk C limit t value)
      k st req))).length ≤ entryBudget M Q := by
  refine entryBudget_le req _ ?_ ?_
  · simp only [hostCall, Guarded.session, Select.Meter.step_value R fill bk C hh k limit t value]
    exact ok.op le _ k req
  · rintro x rfl
    simp only [hostCall, Guarded.session, Select.Meter.step_value R fill bk C hh k limit t value]
    exact ok.snap le _ k x

end One

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits}
    {t : Ticket m q r L} {f : MapKey (P t.z) (bits t.z)}
    {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)}
    {st : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}

theorem reached_entries (h : t.reached S f v R st i log win) (le : log.length ≤ q t.z + 1) :
    (∀ e ∈ log, (queryCode e).length ≤ entryBudget (m t.z) (q t.z)) ∧ i ≤ log.length := by
  unfold Ticket.reached at h
  induction h with
  | start => exact ⟨(fun _ he ↦ nomatch he), le_rfl⟩
  | @after s i log win prior req ih =>
    rw [List.length_append, List.length_singleton] at le ⊢
    have bound : log.length ≤ q t.z + 1 := Nat.le_of_succ_le le
    obtain ⟨old, count⟩ := ih bound
    refine ⟨fun e he ↦ ?_,Nat.add_le_add count ?_⟩
    · rcases List.mem_append.mp he with mem | mem
      · exact old e mem
      · rw [List.mem_singleton.mp mem]
        unfold Ticket.trialGame Guarded.game
        exact (reached_within prior).entry bound _ _ _ _ _ _ _ _ _ req
    · cases req <;> simp [Request.cost]

theorem reached_size (h : t.reached S f v R st i log win) (le : log.length ≤ q t.z + 1) :
    (logCode log).length ≤ logBudget (m t.z) (q t.z) ∧ i ≤ q t.z + 1 := by
  obtain ⟨entries, count⟩ := reached_entries h le
  refine ⟨listBudget_le (by simpa using le) ?_,count.trans le⟩
  intro x hx
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hx
  exact entries e mem

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
