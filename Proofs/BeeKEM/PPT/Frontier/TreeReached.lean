module

public import Proofs.BeeKEM.PPT.Frontier.TreeMessageBudget
public import Proofs.BeeKEM.PPT.Frontier.ClientShort

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

open Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (input)

variable {W : Wire P} {z Q h N : Nat}

namespace MessageSize

def Bounded (W : Wire P) (z Q h N : Nat) (st : Option (Public.Group (User M) (P z))) : Prop :=
  ∀ g, st = some g → (W.pk z g.net.initial).length ≤ N ∧
    ∀ j, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg j) ∧
      (msgCode W z (g.net.msg j)).length ≤ messageBudget M Q h N

variable {g : Public.Group (User M) (P z)} {st : Option (Public.Group (User M) (P z))}

theorem Bounded.empty : Bounded W z Q h N (M := M) none := fun _ h ↦ nomatch h

theorem Bounded.publish (prior : Bounded W z Q h N (some g)) (u : User M)
    (a : Message (User M) (P z)) (good : MsgKeys (fun p ↦ (W.pk z p).length ≤ N) a ∧
      (msgCode W z a).length ≤ messageBudget M Q h N) :
    Bounded W z Q h N (some (g.publish u a)) := by
  intro _ eq
  cases eq
  refine ⟨(prior g rfl).1, fun j ↦ ?_⟩
  simp only [Public.Group.publish, Public.Group.network]
  split
  · exact good
  · exact (prior g rfl).2 j

theorem Bounded.deliver (prior : Bounded W z Q h N (some g)) (u : User M) (c : Nat)
    (x : User M) : Bounded W z Q h N (g.deliver u c x).state := by
  unfold Public.Group.deliver
  split
  · exact prior
  · split
    · split
      · intro _ eq
        cases eq
        exact prior g rfl
      · exact prior
    · exact prior

section Session

variable (R : Mask M Q) (fill : (P z).SK) (bk : Select.Book (P z))
    (C : Wide.Meter.Cache (P z) M Q h) (hh : 0 < h) (cap : (cacheCode W z C).length ≤ N)
    (k : Nat)

include cap in
theorem Bounded.process (prior : Bounded W z Q h N st) (room : Public.boundary st < Q+2)
    (req : Request (User M)) :
    Bounded W z Q h N ((input R fill bk C hh).process k st req).state := by
  cases st with
  | none =>
    cases req with
    | create u xs =>
      cases xs
      · intro _ eq
        cases eq
        exact ⟨initial_short W z R fill bk C hh N cap u,
          fun _ ↦ add_good W z R fill bk C hh N cap u⟩
      · exact .empty
    | _ => exact .empty
  | some g =>
    change g.rank < Q+2 at room
    obtain ⟨initial, msgs⟩ := prior g rfl
    have keys := fun j (_ : j ∈ g.seen) ↦ (msgs j).1
    cases req with
    | add u x =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (add_good W z R fill bk C hh N cap x)
      · exact prior
    | remove u x =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (remove_good W z Q h N g u x room.le initial keys)
      · exact prior
    | update u =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (update_good W z R fill bk C hh N cap g u room initial keys)
      · exact prior
    | deliver u c x => exact prior.deliver u c x
    | create _ xs => cases xs <;> exact prior
    | _ => exact prior

variable {s : Public.State (User M) (P z)} {n i : Nat} {log : List (Query (User M))}
    {win : Bool} (limit : Nat) (tape : Nat → IdealSecret.Bits n)
    (value : Public.Root (User M) (P z) → IdealSecret.Bits n)

include cap in
theorem Bounded.call (prior : Bounded W z Q h N s.1) (room : Public.boundary s.1 < Q+2)
    (req : Request (User M)) :
    Bounded W z Q h N
      (hostCall (Guarded.session R hh fill bk C limit tape value) k s req).state.1 := by
  simp only [hostCall, Guarded.session, Meter.step_value R fill bk C hh k limit tape value]
  cases req with
  | challenge | reveal => exact prior
  | _ => exact prior.process R fill bk C hh cap k room _

include cap in
theorem bounded_session
    (prior : HostReached (Guarded.session R hh fill bk C limit tape value) k s i log win)
    (le : log.length ≤ Q+1) : Bounded W z Q h N s.1 := by
  induction prior with
  | start => exact .empty
  | after prev req ih =>
    rw [List.length_append, List.length_singleton] at le
    have rank := HostReached.boundary R hh fill bk C limit tape value prev
    exact (ih (Nat.le_of_succ_le le)).call R fill bk C hh cap k limit tape value
      ((rank.trans le).trans_lt (Nat.lt_succ_self _)) req

end Session

theorem Bounded.length (prior : Bounded W z Q h N st) (le : Public.boundary st ≤ Q+2) :
    (maybeCode (groupCode W z Q) st).length ≤
      ledgerBound M Q (messageBudget M Q h N) + 3 := by
  cases st with
  | none =>
    change 1 ≤ _
    omega
  | some g =>
    obtain ⟨initial, msgs⟩ := prior g rfl
    have bound := groupCode_length W z Q _ g le (initial.trans (messageBudget_ge M Q h N))
      (fun j _ ↦ (msgs j).2)
    simp only [maybeCode, present, size_pair, List.length_singleton]
    omega

end MessageSize

variable {bits m q r L : Nat → Nat} {S : Setup P bits} {t : Ticket m q r L}
    {f : MapKey (P t.z) (bits t.z)} {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)}
    {st : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}

theorem reached_ledger (W : Wire P) (N : Nat)
    (cap : (cacheCode W t.z
      (Select.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value).length ≤ N)
    (prior : t.reached S f v R st i log win) (le : log.length ≤ q t.z+1) :
    (maybeCode (groupCode W t.z (q t.z)) st.1).length ≤
      ledgerBound (m t.z) (q t.z) (messageBudget (m t.z) (q t.z) (Varying.height q t.z) N) + 3 := by
  refine MessageSize.Bounded.length ?_ ((Ticket.reached_boundary prior).trans (Nat.succ_le_succ le))
  unfold Ticket.reached Ticket.trialGame Guarded.game at prior
  exact MessageSize.bounded_session R (S.fill t.z) _ _ (Varying.positive q t.z) cap
    t.k _ _ _ prior le

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
