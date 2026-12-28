module

public import Proofs.BeeKEM.PPT.Frontier.LayerLengthPatch
public import Proofs.BeeKEM.PPT.Frontier.LayerLog

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM
open Live Live.Wide TreeStack Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels.Meter (input)
open MessageSize

variable {P : Nat → Suite} {M Q h : Nat}

section Session

variable {W : Wire P} {z N : Nat}
    {st : Option (Public.Group (User M) (P z))}
    (R : Levels.Profile M Q) (fill : (P z).SK) (bk : Select.Book (P z))
    (x : Draw (P z) M Q h) (C : Wide.Meter.Cache (P z) M Q h) (hh : 0 < h)
    (cap : (cacheCode W z C).length ≤ N)
    (extra : ∀ j l i, (W.ct z (Levels.localBox C.book x j l i)).length ≤ N)
    (k : Nat)

include cap extra in
theorem bounded_process (prior : Bounded W z Q h N st) (room : Public.boundary st < Q+2)
    (req : Request (User M)) :
    Bounded W z Q h N ((input R fill bk x C hh).process k st req).state := by
  cases st with
  | none =>
    cases req with
    | create u xs =>
      cases xs
      · intro _ eq
        cases eq
        exact ⟨book_short W z C N cap (Wide.init u),
          fun _ ↦ add_good W z R.leaves fill bk C hh N cap u⟩
      · exact .empty
    | _ => exact .empty
  | some g =>
    change g.rank < Q+2 at room
    obtain ⟨initial, msgs⟩ := prior g rfl
    have keys := fun j (_ : j ∈ g.seen) ↦ (msgs j).1
    cases req with
    | add u y =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (add_good W z R.leaves fill bk C hh N cap y)
      · exact prior
    | remove u y =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (remove_good W z Q h N g u y room.le initial keys)
      · exact prior
    | update u =>
      rw [Public.Inputs.process]
      split
      · exact prior.publish u _ (update_bounded W z R fill bk x C hh N cap extra g u room initial keys)
      · exact prior
    | deliver u c y => exact prior.deliver u c y
    | create _ xs => cases xs <;> exact prior
    | _ => exact prior

variable {s : Public.State (User M) (P z)} {n : Nat} (limit : Nat)
    (tape : Nat → IdealSecret.Bits n)
    (value : Public.Root (User M) (P z) → IdealSecret.Bits n)

include cap extra in
theorem bounded_call (prior : Bounded W z Q h N s.1) (room : Public.boundary s.1 < Q+2)
    (req : Request (User M)) :
    Bounded W z Q h N
      (hostCall (session R hh fill bk x C limit tape value) k s req).state.1 := by
  simp only [hostCall, session, Levels.Meter.step_value R fill bk x C hh k limit tape value]
  cases req with
  | challenge | reveal => exact prior
  | _ => exact bounded_process R fill bk x C hh cap extra k prior room _

end Session

variable {bits m q r : Nat → Nat} {S : Setup P bits} {t : Seat m q r}
    {f : MapKey (P t.z) (bits t.z)} {v : t.Scene P bits}
    {R : Levels.Profile (m t.z) (q t.z)}
    {s : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}

theorem reached_ledger (W : Wire P) (N : Nat)
    (cap : (cacheCode W t.z
      (Levels.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value).length ≤ N)
    (extra : ∀ j l i, (W.ct t.z (Levels.localBox
      (Levels.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value.book
      v.side.1.1.1 j l i)).length ≤ N)
    (reach : reached t S f v R s i log win) (le : log.length ≤ q t.z+1) :
    (maybeCode (groupCode W t.z (q t.z)) s.1).length ≤
      ledgerBound (m t.z) (q t.z) (messageBudget (m t.z) (q t.z) (Varying.height q t.z) N) + 3 := by
  refine Bounded.length ?_ ((reached_boundary reach).trans (Nat.succ_le_succ le))
  unfold reached at reach
  induction reach with
  | start => exact .empty
  | after prev req ih =>
    rw [List.length_append, List.length_singleton] at le
    have rank := reached_boundary prev
    unfold trialGame game
    exact bounded_call R (S.fill t.z) _ v.side.1.1.1 _ (Varying.positive q t.z) cap extra t.k
      _ _ _ (ih (Nat.le_of_succ_le le)) ((rank.trans le).trans_lt (Nat.lt_succ_self _)) req

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
