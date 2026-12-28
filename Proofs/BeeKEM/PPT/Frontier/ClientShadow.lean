module

public import Proofs.BeeKEM.PPT.Frontier.ClientSyntax

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Pack.Syntax (UnitSuite)
open TreeStack (size_pair size_unary)

def unitBound (M : Nat) := 2*M + 20
def recordBound (M Q : Nat) := 4*M + Q + 20 + viewBudget Q

def shadowBound (M Q : Nat) :=
  pairBudget (ledgerBound M Q (unitBound M) + 3) (listBudget (Q+1) (recordBound M Q))

theorem shadowBound_mono {m q : Nat} (hm : M ≤ m) (hq : Q ≤ q) :
    shadowBound M Q ≤ shadowBound m q := by
  have le := ledgerBound_mono hm hq (show unitBound M ≤ unitBound m by unfold unitBound; omega)
  unfold shadowBound recordBound viewBudget pairBudget listBudget
  gcongr

@[fun_prop] theorem shadowBound_time {m q : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x ↦ shadowBound (m x) (q x)) enc encUnary := by
  unfold shadowBound unitBound recordBound viewBudget pairBudget listBudget
  fun_prop

private theorem addBound (x : User M) :
    (addMsg x.val []).length ≤ unitBound M := by
  simp only [addMsg, unitBound, size_pair, size_unary, List.length_nil]
  omega

private theorem removeBound (x : User M) :
    (removeMsg x.val []).length ≤ unitBound M := by
  simp only [removeMsg, unitBound, size_pair, size_unary, List.length_nil]
  omega

private theorem updateBound (x : User M) :
    (updateMsg x.val (pair [] []) []).length ≤ unitBound M := by
  simp only [updateMsg, unitBound, size_pair, size_unary, List.length_nil]
  omega

variable {st : Pack.Syntax.State (User M)} {g : Public.Group (User M) UnitSuite}

theorem Kept.syntax_step (prior : Kept unitWire 0 i (unitBound M) st) (req : Request (User M)) :
    Kept unitWire 0 (i+1) (unitBound M) (Pack.Syntax.step st req).state := by
  cases st with
  | none =>
    cases req with
    | create u xs =>
      cases xs with
      | nil => exact Kept.create (W := unitWire) (z := 0) u () (addBound u)
      | cons => exact .empty
    | _ => exact .empty
  | some g =>
    cases req with
    | deliver u c x => exact prior.deliver u c x
    | create u xs => cases xs <;> exact prior.wait
    | add u x =>
      simp only [Pack.Syntax.step, Pack.Syntax.ordinary]
      split
      · exact prior.publish u (.add x ()) (addBound x)
      exact prior.wait
    | remove u x =>
      simp only [Pack.Syntax.step, Pack.Syntax.ordinary]
      split
      · exact prior.publish u (.remove x []) (removeBound x)
      exact prior.wait
    | update u =>
      simp only [Pack.Syntax.step, Pack.Syntax.ordinary]
      split
      · exact prior.publish u (.update u ⟨(),[]⟩ []) (updateBound u)
      exact prior.wait
    | _ => exact prior.wait

theorem recordBound_le {X Y : Type} (req : Request (User M)) (a : Answer X Y)
    (op : a.op ≤ Q+2) (seen : ∀ x, req = .compromise x → ∀ j ∈ a.seen, j < Q+2) :
    (queryCode (req.record a)).length ≤ recordBound M Q := by
  cases req with
  | compromise x =>
    have len := viewBudget_le (seen x rfl)
    simp only [Request.record, queryCode, recordBound, size_pair, size_unary, List.length_nil]
    omega
  | _ =>
    simp only [Request.record, queryCode, recordBound, size_pair, size_unary, List.length_nil]
    omega

private theorem eventBound (le : g.rank ≤ Q+2) (u : User M) (c : Nat) :
    (g.index u c).getD 0 ≤ Q+2 := by
  cases hit : g.index u c with
  | none => exact Nat.zero_le _
  | some i => exact (seen_bound Q g le i (event_limits hit).1).le

private theorem deliverBound (le : g.rank ≤ Q+2) (u : User M) (c : Nat) (x : User M) :
    (g.deliver u c x).op ≤ Q+2 := by
  unfold Public.Group.deliver
  cases hit : g.index u c with
  | none => exact Nat.zero_le _
  | some i =>
    simp only [dite_eq_left (event_limits hit).1]
    split
    · exact (seen_bound Q g le i (event_limits hit).1).le
    exact Nat.zero_le _

theorem stepBound (le : Public.boundary st ≤ Q+2) (req : Request (User M)) :
    (Pack.Syntax.step st req).op ≤ Q+2 := by
  cases st with
  | none =>
    cases req with
    | create u xs => cases xs <;> exact Nat.zero_le _
    | _ => exact Nat.zero_le _
  | some g =>
    change g.rank ≤ Q+2 at le
    cases req with
    | challenge u c | reveal u c => exact eventBound le u c
    | deliver u c x => exact deliverBound le u c x
    | create u xs => cases xs <;> exact Nat.zero_le _
    | compromise => exact Nat.zero_le _
    | _ =>
      simp only [Pack.Syntax.step, Pack.Syntax.ordinary]
      split
      · exact le
      exact Nat.zero_le _

theorem syntax_record (le : Public.boundary st ≤ Q+2) (req : Request (User M)) :
    (queryCode (req.record (Pack.Syntax.step st req))).length ≤ recordBound M Q := by
  apply recordBound_le _ _ (stepBound le req)
  rintro x rfl
  cases st with
  | none => exact fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  | some g => exact inbox_bound Q g le x

structure Clean (Q i : Nat) (v : Observe.State (User M)) : Prop where
  kept : Kept unitWire 0 i (unitBound M) v.s
  count : v.log.length = i
  entries : ∀ e ∈ v.log, (queryCode e).length ≤ recordBound M Q

variable {v : Observe.State (User M)}

theorem Clean.start : Clean Q 0 (M := M) Observe.start :=
  ⟨.empty, rfl, fun _ h ↦ by contradiction⟩

theorem Clean.step (ok : Clean Q i v) (le : i < Q+1) (req : Request (User M)) :
    Clean Q (i+1) (Observe.step v req).value := by
  refine ⟨ok.kept.syntax_step req, ?_, ?_⟩
  · rw [Observe.step_log, List.length_append, ok.count]
    rfl
  · rw [Observe.step_log]
    intro e he
    rcases List.mem_append.mp he with prior | last
    · exact ok.entries e prior
    rw [List.mem_singleton.mp last]
    exact syntax_record (ok.kept.rank.trans (Nat.succ_le_succ le.le)) _

theorem Clean.size (ok : Clean Q i v) (le : i ≤ Q+1) :
    (shadow Q v).length ≤ shadowBound M Q := by
  refine pairBudget_le (ok.kept.size le) (listBudget_le ?_ ?_)
  · rwa [List.length_map, ok.count]
  · intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    exact ok.entries e he

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
