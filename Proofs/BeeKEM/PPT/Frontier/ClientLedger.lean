module

public import Proofs.BeeKEM.PPT.Frontier.ClientRecord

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

open TreeStack (size_pair size_unary)

structure Kept (W : Wire P) (z i n : Nat) (st : Veil.Cache (User M) (P z)) : Prop where
  rank : Public.boundary st ≤ i+1
  initial : ∀ g, st = some g → (W.pk z g.net.initial).length ≤ n
  messages : ∀ g, st = some g → ∀ j, (msgCode W z (g.net.msg j)).length ≤ n
  later : ∀ g, st = some g → ∀ j, g.rank ≤ j → g.net.dag.past j = ∅

variable {st : Veil.Cache (User M) (P z)} {g : Public.Group (User M) (P z)}

theorem Kept.empty : Kept W z i n (M := M) none := by
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_, ?_, ?_⟩ <;> intro _ h <;> contradiction

theorem Kept.wait (prior : Kept W z i n st) : Kept W z (i+1) n st :=
  { prior with rank := prior.rank.trans (Nat.le_succ _) }

theorem Kept.create (x : User M) (pk : (P z).PK) (small : (addMsg x.val (W.pk z pk)).length ≤ n) :
    Kept W z i n (some (Public.Group.create x pk)) := by
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_, ?_, ?_⟩
  · intro _ eq
    cases eq
    change (W.pk z pk).length ≤ n
    simp only [addMsg, size_pair] at small
    omega
  · intro _ eq _
    cases eq
    exact small
  · intro _ eq _ _
    cases eq
    rfl

theorem Kept.publish (prior : Kept W z i n (some g)) (u : User M) (msg : Message (User M) (P z))
    (small : (msgCode W z msg).length ≤ n) :
    Kept W z (i+1) n (some (g.publish u msg)) := by
  have next : (g.publish u msg).rank = g.rank + 1 := nextId_insert g.seen
  refine ⟨next.trans_le (Nat.succ_le_succ prior.rank), ?_, ?_, ?_⟩
  · intro _ eq
    cases eq
    exact prior.initial g rfl
  · intro _ eq j
    cases eq
    change (msgCode W z (if j = g.rank then msg else g.net.msg j)).length ≤ n
    split
    · exact small
    exact prior.messages g rfl j
  · intro _ eq j hj
    cases eq
    rw [next] at hj
    have out : j ∉ g.seen := fun h ↦ (lt_nextId h).not_ge (Nat.le_of_succ_le hj)
    change parents g.net.dag g.seen (g.inbox u) j = ∅
    change nextId g.seen < j at hj
    rw [parents, ite_eq_right (Nat.ne_of_gt hj), ite_eq_right out]

theorem Kept.deliver (prior : Kept W z i n (some g)) (u : User M) (c : Nat) (x : User M) :
    Kept W z (i+1) n (g.deliver u c x).state := by
  unfold Public.Group.deliver
  split
  · exact prior.wait
  · split
    · split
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
      · exact prior.wait
    · exact prior.wait

private theorem created_short (x : User M) (pk : (P z).PK)
    (small : (responseCode S W z (.inl (.created x pk))).length ≤ n) :
    (addMsg x.val (W.pk z pk)).length ≤ n := by
  simp only [responseCode, replyCode, labelWord, addMsg, size_pair, size_unary,
    unaryWord_length] at *
  omega

private theorem published_short (c : Nat) (e : Entry (User M) (P z))
    (small : (responseCode S W z (.inl (.published c e))).length ≤ n) :
    (msgCode W z e.msg).length ≤ n := by
  simp only [responseCode, replyCode, labelWord, entryCode, entryWord, size_pair] at small
  omega

theorem Kept.record (prior : Kept W z i n st) (req : Request (User M))
    (y : Response (User M) (P z) (bits z)) (short : (responseCode S W z y).length ≤ n) :
    Kept W z (i+1) n (Veil.record st req y) := by
  cases st with
  | none =>
    rcases y with (_|_|⟨u,pk⟩|_|_|_) | (_|_)
    all_goals try exact .empty
    exact .create u pk (created_short u pk short)
  | some g =>
    rcases y with (_|_|_|⟨c,e⟩|_|_) | (_|_)
    all_goals try exact prior.publish e.author e.msg (published_short c e short)
    all_goals
      cases req with
      | deliver u c x => exact prior.deliver u c x
      | _ => exact prior.wait

theorem Kept.dag (prior : Kept W z i n st) (le : i ≤ Q+1) :
    DagBound Q (Public.graph (st,∅)) := by
  intro j hj
  cases st with
  | none => rfl
  | some g =>
    have len : g.rank ≤ i+1 := prior.rank
    exact prior.later g rfl j (by omega)

theorem Kept.size (prior : Kept W z i n st) (le : i ≤ Q+1) :
    (publicCache W z Q st).length ≤ ledgerBound M Q n + 3 := by
  cases st with
  | none =>
    change 1 ≤ _
    omega
  | some g =>
    have len : g.rank ≤ i+1 := prior.rank
    have room := groupCode_length W z Q n g (by omega) (prior.initial g rfl)
      (fun j _ ↦ prior.messages g rfl j)
    simp only [publicCache, maybeCode, present, size_pair, List.length_singleton]
    omega

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
