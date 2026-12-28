module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientJournal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open TreeStack (size_pair size_unary)
open ClientView (ctr)
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open ClientView (Kept recordBound)

variable {V : Suite} {g : Phase.Seen (User M) (P z)} {j : Nat} {qs : List (Query (User M))}

private theorem kept_delivery {g : Public.Group (User M) (P z)}
    (prior : Kept W z i n (some g)) (x : User M) (k : Nat) :
    Kept W z (i+1) n (some (Phase.delivered g x k)) := by
  unfold Phase.delivered
  split
  · refine ⟨prior.wait.rank, ?_, ?_, ?_⟩
    · intro _ eq
      cases eq
      exact prior.initial g rfl
    · intro _ eq
      cases eq
      exact prior.messages g rfl
    · intro _ eq
      cases eq
      exact prior.later g rfl
  exact prior.wait

theorem kept (prior : Kept W z i n g) (req : Request (User M))
    (y : Phase.Answer (User M) (P z) (bits z)) (hy : (responseCode S W z y).length ≤ n) :
    Kept W z (i+1) n (Phase.advance g req y) := by
  rcases y with y|y
  · cases y with
    | created u pk =>
      have blank : Kept W z i n (M := M) none := .empty
      exact blank.record (S := S) req (.inl (.created u pk)) hy
    | published c e =>
      cases g <;> exact prior.record (S := S) (.update e.author) (.inl (.published c e)) hy
    | delivered k =>
      cases req with
      | deliver _ _ x =>
        cases g with
        | none => exact .empty
        | some g => exact kept_delivery prior x k
      | _ => exact prior.wait
    | _ => exact prior.wait
  exact prior.wait

private theorem issued_le {g : Phase.Seen (User M) V} (le : Public.boundary g ≤ Q+2)
    (y : Phase.Answer (User M) V n) : Phase.issue g y ≤ Q+2 := by
  rcases y with (_|_|_|_|_|_) | _
  all_goals try exact Nat.zero_le _
  cases g with
  | none => exact Nat.zero_le _
  | some => exact le

private theorem found_le {g : Phase.Seen (User M) V} (le : Public.boundary g ≤ Q+2)
    (x : User M) (c : Nat) : (g.bind fun t ↦ t.index x c).getD 0 ≤ Q+2 := by
  cases g with
  | none => exact Nat.zero_le _
  | some g =>
    simp only [Option.bind_some]
    cases hit : g.index x c with
    | none => exact Nat.zero_le _
    | some h => exact (seen_bound Q g le h (event_limits hit).1).le

private theorem inbox_le {g : Phase.Seen (User M) V} (le : Public.boundary g ≤ Q+2)
    (x : User M) : (viewCode (g.elim ∅ fun t ↦ t.inbox x)).length ≤ viewBudget Q := by
  apply viewBudget_le
  cases g with
  | none => exact fun i hi ↦ (Finset.notMem_empty i hi).elim
  | some g => exact inbox_bound Q g le x

theorem record_le {g : Phase.Seen (User M) V} (le : Public.boundary g ≤ Q+2)
    (req : Request (User M)) (y : Phase.Answer (User M) V n) :
    (queryCode (Phase.record g req y)).length ≤ recordBound M Q := by
  have paid := issued_le le y
  cases req with
  | challenge u c =>
    have id := found_le le u c
    simp only [Phase.record, queryCode, recordBound, size_pair, size_unary, List.length_nil]
    omega
  | compromise u =>
    have vis := inbox_le le u
    simp only [Phase.record, queryCode, recordBound, size_pair, size_unary, List.length_nil]
    omega
  | _ =>
    simp only [Phase.record, queryCode, recordBound, size_pair, size_unary, List.length_nil]
    omega

structure Journal (W : Wire P) (z Q i n : Nat) (g : Phase.Seen (User M) (P z))
    (qs : List (Query (User M))) (j : Nat) : Prop where
  state : Kept W z i n g
  count : qs.length = i
  entries : ∀ e ∈ qs, (queryCode e).length ≤ recordBound M Q
  calls : j ≤ i

theorem Journal.start : Journal W z Q 0 n (M := M) none [] 0 :=
  ⟨.empty, rfl, fun _ h ↦ by contradiction, le_rfl⟩

theorem Journal.next (ok : Journal W z Q i n g qs j) (lt : i < Q+1)
    (req : Request (User M)) (y : Phase.Answer (User M) (P z) (bits z))
    (hy : (responseCode S W z y).length ≤ n) :
    Journal W z Q (i+1) n (Phase.advance g req y) (Phase.record g req y :: qs) (j+req.cost) := by
  refine ⟨kept ok.state req y hy, congrArg Nat.succ ok.count, ?_,
    Nat.add_le_add ok.calls (by cases req <;> simp [Request.cost])⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | old
  · exact record_le (ok.state.rank.trans (Nat.succ_le_succ lt.le)) req y
  exact ok.entries e old

def rowBound (M Q : Nat) :=
  pairBudget (pairBudget (pairBudget M 0) (pairBudget (Q+2) (viewBudget Q)))
    (pairBudget (pairBudget (listBudget (Q+2) (viewBudget Q)) (listBudget (M+1) (viewBudget Q)))
      (pairBudget 0 (listBudget (M+1) (viewBudget Q))))

private theorem sent_size (g : Public.Group (User M) V) (le : g.rank ≤ Q+2) (u : User M) :
    (encList encUnary (g.sent u)).length ≤ viewBudget Q := by
  rw [Public.Group.sent, sent_order]
  exact viewBudget_le (fun j hj ↦ seen_bound Q g le j (Finset.mem_filter.mp hj).1)

theorem row_size (g : Public.Group (User M) V) (le : g.rank ≤ Q+2) :
    (encodeRow Q g).length ≤ rowBound M Q := by
  refine pairBudget_le (pairBudget_le (pairBudget_le ?_ le_rfl)
    (pairBudget_le ?_ (viewBudget_le (seen_bound Q g le))))
    (pairBudget_le (pairBudget_le (tabBudget_le ?_) (arrBudget_le (sent_size g le)))
      (pairBudget_le le_rfl (arrBudget_le fun x ↦ viewBudget_le (inbox_bound Q g le x))))
  · rw [unaryWord_length]
    exact Nat.le_of_lt_succ g.net.creator.isLt
  · rw [unaryWord_length]
    exact le
  intro i hi
  exact viewBudget_le fun j hj ↦ (g.net.dag.ranked hj).trans hi

theorem Journal.cache_size (ok : Journal W z Q i n g qs j) (le : i ≤ Q+1) :
    (cache Q (Phase.Meter.store g)).length ≤ rowBound M Q + 3 := by
  have len := ok.state.rank.trans (Nat.succ_le_succ le)
  rw [cache_store]
  cases g with
  | none => change 1 ≤ _; omega
  | some g =>
    have h := row_size (Q := Q) g len
    simp only [maybeCode, present, size_pair, List.length_singleton]
    omega

theorem Journal.log_size (ok : Journal W z Q i n g qs j) (le : i ≤ Q+1) :
    (logCode qs.reverse).length ≤ listBudget (Q+1) (recordBound M Q) := by
  refine listBudget_le ?_ ?_
  · rwa [List.length_map, List.length_reverse, ok.count]
  · intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    exact ok.entries e (List.mem_reverse.mp he)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient
