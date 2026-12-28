module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

namespace Local

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

namespace ViewData

variable {P : Plan m q} {trigger : Event} {pre : List (Query (User m))} {l : View}

def relevant (e : Event) (x : User m) (r : Query (User m)) := e.test x r || issuedBy x r

theorem tick_filter : tick x (qs.filter (relevant trigger x)) = tick x qs := by
  unfold tick
  rw [List.countP_filter]
  congr 1
  funext op
  cases a : issuedBy x op <;> simp [relevant,a]

theorem since_filter :
    since trigger x d (qs.filter (relevant trigger x)) = since trigger x d qs := by
  induction qs generalizing d with
  | nil => rfl
  | cons a l ih =>
    cases d with
    | zero => rw [since,since]; exact tick_filter
    | succ d =>
      by_cases h : relevant trigger x a = true
      · rw [List.filter_cons_of_pos h,since,since]
        exact ih
      have off : trigger.test x a = false := by
        cases off : trigger.test x a
        · rfl
        exact (h (by simp [relevant,off])).elim
      rw [List.filter_cons_of_neg h]
      conv_rhs => rw [since,off]
      exact ih

def personal (P : Plan m q) (x : User m) (qs : List (Query (User m))) :=
  qs.filter (relevant (P.get x).trigger x)

theorem ready_personal : ready P x (personal P x qs) = ready P x qs := by
  rw [ready,ready,cycles,cycles,personal,since_filter]

theorem next_ready (pos : 0 < d) :
    ready P x (pre ++ [.update x d]) = ready P x (personal P x pre ++ [.update x d]) := by
  rw [← ready_personal (P := P) (x := x) (qs := pre ++ [Query.update x d])]
  simp [personal,List.filter_append,relevant,issuedBy,pos]

def tag (F : Feature m q 2) (pre : List (Query (User m))) (i : Wide.Slot q) :=
  F.get i (throughRow i pre)

theorem challenge {c : Nat} :
    notice F early pre (.challenge x c (i.val+1)) =
      if ∃ a, (a,i.val+1) ∈ Scan.updates pre then
        .read (i.val+1) (decide (tag F pre i = 1))
      else .check true := by
  let r := Query.challenge x c (i.val+1)
  have iff : i.val+1 ∈ Scan.points (pre ++ [r]) ↔ ∃ a, (a,i.val+1) ∈ Scan.updates pre := by
    rw [Scan.mem_points]
    simp only [Scan.mem_updates]
    constructor
    · rintro ⟨_,_,a,up⟩
      exact ⟨a,by simpa [r] using up⟩
    rintro ⟨a,up⟩
    exact ⟨⟨x,c,by simp [r]⟩,Nat.succ_pos _,a,List.mem_append_left _ up⟩
  by_cases h : ∃ a, (a,i.val+1) ∈ Scan.updates pre
  · obtain ⟨a,up⟩ := h
    have mem := iff.mpr ⟨a,up⟩
    rw [notice,ite_eq_left (show ∃ a, (a,i.val+1) ∈ Scan.updates pre from ⟨a,up⟩)]
    dsimp only [r] at mem
    simp only [ite_eq_left mem]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro H
      have yes := H i rfl
      rw [Learning.Journey.cut_before _ ⟨_,Scan.mem_updates.mp up,rfl⟩] at yes
      exact yes
    intro active j same
    obtain rfl := Fin.ext (Nat.succ.inj same)
    rw [Learning.Journey.cut_before _ ⟨_,Scan.mem_updates.mp up,rfl⟩]
    exact active
  have none := mt iff.mp h
  dsimp only [r] at none
  simp only [notice,ite_eq_right h,ite_eq_right none]

def own (pre : List (Query (User m))) (x : User m) (l : View) :=
  l.filter fun e ↦ (x,e) ∈ Scan.updates pre

def joins (pre : List (Query (User m))) (x : User m) (l : View) :=
  l.filter fun e ↦ ∃ y, (y,x,e) ∈ Scan.joins pre

def snapshot (exempt : Bool) (own joins seen : View) (status : Wide.Slot q → Fin 2) : Notice :=
  if exempt && decide (∀ i : Wide.Slot q, i.val+1 ∈ own → status i ≠ 1) then .check true
  else .limit seen (decide (exempt ≠ true → ∀ d ∈ own, ∀ e ∈ joins, e < d))

theorem compromise :
    notice F early pre (.compromise x l) =
      snapshot (early x) (own pre x l) (joins pre x l) l (tag F pre) := by
  have first : free F early pre x l =
      (early x && decide (∀ i : Wide.Slot q, i.val+1 ∈ own pre x l → tag F pre i ≠ 1)) := by
    rw [Bool.eq_iff_iff]
    simp only [free,own,tag,Bool.and_eq_true,decide_eq_true_eq,Finset.mem_filter,and_imp]
  have second : Traffic.inOrder pre l x = true ↔
      ∀ d ∈ own pre x l, ∀ e ∈ joins pre x l, e < d := by
    simp only [Traffic.inOrder_iff,Timing.InOrder,own,joins,Finset.mem_filter,and_imp,
      Scan.mem_updates,Scan.mem_joins]
    exact ⟨fun h d hd up e he ⟨y,hy⟩ ↦ h d hd up e he y hy,
      fun h d hd up e he y hy ↦ h d hd up e he ⟨y,hy⟩⟩
  have eq : decide (early x ≠ true → Traffic.inOrder pre l x = true) =
      decide (early x ≠ true → ∀ d ∈ own pre x l, ∀ e ∈ joins pre x l, e < d) := by
    simp only [second]
  simp only [notice,snapshot,first,eq]

def permit (i : Wide.Slot q) (x : User m)
    (src : User m → Option (Option Nat)) (early : User m → Bool)
    (status : Wide.Slot q → Fin 2) : Bool :=
  decide (∀ y, y ≠ x →
    (src y = some none → early y ≠ true) ∧
    ∀ j : Wide.Slot q, j < i → src y = some (some (j.val+1)) → status j = 1)

theorem sender {post : List (Query (User m))} (real : Learning.Replayed t)
    (actual : Truth t) (eq : t.log = pre ++ .update x (i.val+1) :: post) :
    Check.Eval.pending F early (pre ++ [.update x (i.val+1)]) i x =
      permit i x (Roster.source t.dag t.log (i.val+1)) early (tag F pre) := by
  have up : Query.update x (i.val+1) ∈ t.log := eq.symm ▸ List.mem_append_right _ (.head ..)
  have serial := real.serial
  rw [eq] at serial
  have cur : throughRow i t.log = pre ++ [.update x (i.val+1)] := by
    rw [eq,Check.current serial rfl]
  rw [Check.Eval.pending_eq,← cur,Bool.eq_iff_iff,Check.atSend_iff]
  simp only [Check.AtSend,permit,decide_eq_true_eq]
  have stored (y : User m) (other : y ≠ x) (j : Wide.Slot q) (lt : j < i)
      (src : Roster.source t.dag t.log (i.val+1) y = some (some (j.val+1))) :
      F.get j (throughRow j (throughRow i t.log)) = tag F pre j := by
    have rot := (actual.current _ (Nat.succ_pos _) x y up other _ src).2.2.1
    have past : Query.update y (j.val+1) ∈ pre := by
      have prev := (real.serial.through_update (s := i) y).mpr ⟨rot,lt.le⟩
      rw [cur] at prev
      refine (List.mem_append.mp prev).resolve_right fun bad ↦ ?_
      have same := (Query.update.inj (List.mem_singleton.mp bad)).2
      exact lt.ne (Fin.ext (Nat.succ.inj same))
    rw [cur,Learning.Journey.cut_before _ ⟨_,past,rfl⟩]
    rfl
  apply forall_congr'
  intro y
  have src := Guard.source_eq (i := i) (j := i) real ⟨x,up⟩ le_rfl y
  rw [← src]
  refine imp_congr_right fun other ↦ and_congr Iff.rfl (forall_congr' fun j ↦
    imp_congr_right fun lt ↦ imp_congr_right fun here ↦ ?_)
  rw [stored y other j lt here]

theorem update {post : List (Query (User m))} (real : Learning.Replayed t)
    (actual : Truth t) (eq : t.log = pre ++ .update x (i.val+1) :: post) :
    notice (field P) early pre (.update x (i.val+1)) =
      .check (if ready P x (personal P x pre ++ [.update x (i.val+1)]) then
          permit i x (Roster.source t.dag t.log (i.val+1)) early (tag (field P) pre)
        else true) := by
  dsimp only [notice]
  apply congrArg Notice.check
  have fresh : (field P).get i (pre ++ [.update x (i.val+1)]) = 1 ↔
      ready P x (personal P x pre ++ [.update x (i.val+1)]) = true := by
    rw [← next_ready (Nat.succ_pos _)]
    simp [field,Counter.sender]
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  constructor
  · intro h
    split
    · rename_i ok
      rw [← sender real actual eq]
      exact h i rfl (fresh.mpr ok)
    rfl
  intro h j same yes
  obtain rfl := Fin.ext (Nat.succ.inj same)
  rw [sender real actual eq]
  simpa only [ite_eq_left (fresh.mp yes)] using h

end ViewData

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
