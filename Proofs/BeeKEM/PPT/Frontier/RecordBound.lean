module

public import Proofs.BeeKEM.PPT.Frontier.RecordTags
import Proofs.BeeKEM.Security.SelectLevelsReplayShape

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open TreeStack (size_unary Limited)
open MessageSize (versionBudget patchBudget user_short)

variable {M Q h : Nat}

private theorem zero_msg (g : DAG) (qs : List (Query (User M))) (n : Nat) :
    (network h g qs Q n).msg 0 = .remove 0 [] := by
  change HeaderLog.replay symbol g qs n 0 = _
  induction n with
  | zero => rfl
  | succ n ih => exact (HeaderLog.earlier _ _ _ n (Nat.zero_lt_succ _)).trans ih

private theorem depth_le (g : DAG) (qs : List (Query (User M))) (n : Nat) (hn : n ≤ Q) :
    ((network h g qs Q n).materialize (g.past (n+1))).depth ≤ Nat.clog 2 (Q+2) := by
  let N := network h g qs Q n
  have sub : (g.past (n+1)).filter (fun j ↦ (N.msg j).added.isSome) ⊆ Finset.Ico 1 (n+1) := by
    intro j hj
    obtain ⟨past, add⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_Ico.mpr ⟨?_,g.ranked past⟩
    cases j with
    | zero =>
      have eq : N.msg 0 = .remove 0 [] := zero_msg g qs n
      rw [eq] at add
      contradiction
    | succ j => exact Nat.succ_pos _
  have adds : addCountOn N (g.past (n+1)) ≤ n := by
    simpa only [addCountOn, Nat.card_Ico, Nat.add_sub_cancel] using Finset.card_le_card sub
  exact (depth_materialize N _).trans
    (Nat.clog_mono_right _ (Nat.add_le_add_right (adds.trans hn) 2))

theorem depth (g : DAG) (qs : List (Query (User M))) (n : Nat) (hn : n ≤ Q)
    (room : Nat.clog 2 (Q+2) < h) :
    ((network h g qs Q n).materialize (g.past (n+1))).depth < h :=
  (depth_le g qs n hn).trans_lt room

def budget (M Q h : Nat) := listBudget (Q+2) (messageBudget M Q h (Wide.count M Q h))

@[fun_prop] theorem budget_time {A : Type} {enc : A ↪ Word} {M Q h : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun x ↦ budget (M x) (Q x) (h x)) enc encUnary := by
  unfold budget listBudget Wide.count
  fun_prop

local notation "W" => wire M Q h
local notation "N" => Wide.count M Q h

private theorem tag_short (p : Tags M Q h) : ((W).pk 0 p).length ≤ N := by
  change (unaryWord (num M Q h p).val).length ≤ N
  rw [unaryWord_length]
  exact (num M Q h p).isLt.le

private theorem version_short (v : Version (Scheme M Q h)) (boxes : v.boxes.length ≤ Q+2) :
    (versionCode W 0 v).length ≤ versionBudget Q N := by
  refine pairBudget_le (tag_short _) (pairBudget_le (tag_short _) (listBudget_le ?_ ?_))
  · rwa [List.length_map]
  intro w hw
  obtain ⟨⟨p,c⟩,_,rfl⟩ := List.mem_map.mp hw
  exact pairBudget_le (tag_short p) (show ((W).ct 0 c).length ≤ N from Nat.zero_le _)

private theorem remove_short (x : User M) (ds : List (Tags M Q h))
    (le : ds.length ≤ directBudget Q) :
    (msgCode W 0 (.remove x ds)).length ≤ messageBudget M Q h N := by
  refine pairBudget_le (by rw [size_unary]; decide) (pairBudget_le (user_short x) ?_)
  refine (listBudget_le (n := directBudget Q) (b := N) (by rwa [List.length_map]) ?_).trans
    (Nat.le_add_left _ _)
  intro w hw
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
  exact tag_short p

private theorem send_short (g : DAG) (qs : List (Query (User M))) (n : Nat) (hn : n ≤ Q)
    (room : Nat.clog 2 (Q+2) < h) (a : Action (User M) (Scheme M Q h)) :
    let t := (network h g qs Q n).materialize (g.past (n+1))
    (msgCode W 0 (a.send (Header.keys _) t)).length ≤ messageBudget M Q h N := by
  intro t
  have fit : Fits t (Q+1) := Replay.fits_before (network h g qs Q n) ⟨n,Nat.lt_succ_of_le hn⟩
  have direct (x : User M) : (t.direct x).length ≤ directBudget Q := by
    have count := Lottery.Audit.ancestors (q := Q) g ⟨n,Nat.lt_succ_of_le hn⟩
    have high : t.depth ≤ Q+4 :=
      (depth_le g qs n hn).trans ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans
        (Nat.le_add_right (Q+2) 2))
    exact ((Limited.materialize (network h g qs Q n) (g.past (n+1))).direct
      fit.perfect x).trans (Nat.add_le_add_right (Nat.mul_le_mul high (Nat.le_succ_of_le count)) 1)
  cases a with
  | add _ x p =>
    refine pairBudget_le (by rw [size_unary]; decide)
      (pairBudget_le (user_short x) ((tag_short p).trans ?_))
    unfold patchBudget pairBudget
    omega
  | remove _ x => exact remove_short x _ (direct x)
  | update x τ =>
    let path := (t.plan (Header.keys _) x τ).path
    have plen : path.layers.length ≤ h :=
      (Tree.plan_length fit.perfect x).le.trans (depth g qs n hn room).le
    have patch : (patchCode W 0 path).length ≤ patchBudget Q h N := by
      refine pairBudget_le (tag_short _) (listBudget_le ?_ ?_)
      · rwa [List.length_map]
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      apply version_short v
      have rows := (Replay.short_send fit (Header.keys _) (.update x τ)).2
      have le := rows (v.boxes.map Prod.fst)
        (List.mem_map.mpr ⟨v,List.mem_reverse.mpr hv,rfl⟩)
      rwa [List.length_map] at le
    refine pairBudget_le (size_unary 2).le (pairBudget_le (user_short x)
      (pairBudget_le patch (listBudget_le ?_ ?_)))
    · rw [List.length_map]
      exact direct x
    intro w hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    exact tag_short p

private theorem msg_short (g : DAG) (qs : List (Query (User M))) (n : Nat) (hn : n ≤ Q+1)
    (room : Nat.clog 2 (Q+2) < h) (i : Nat) :
    (msgCode W 0 ((network h g qs Q n).msg i)).length ≤ messageBudget M Q h N := by
  change (msgCode W 0 (HeaderLog.replay symbol g qs n i)).length ≤ _
  induction n with
  | zero => exact remove_short 0 [] (Nat.zero_le _)
  | succ n ih =>
    by_cases same : i = n+1
    · subst i
      rw [HeaderLog.now]
      exact send_short g qs n (Nat.le_of_succ_le_succ hn) room _
    simp only [HeaderLog.replay, ite_eq_right same]
    exact ih (Nat.le_of_succ_le hn)

theorem messages_length (g : DAG) (qs : List (Query (User M))) (n : Nat) (hn : n ≤ Q+1)
    (room : Nat.clog 2 (Q+2) < h) :
    (messages M Q h g qs n).length ≤ budget M Q h :=
  tabBudget_le fun i _ ↦ msg_short g qs n hn room i

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
