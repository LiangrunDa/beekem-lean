module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

def RoundLogged (a : User m) (d : Nat) (log : List (Query (User m))) : Prop :=
  Query.update a (d+1) ∈ log ∧ Query.compromise a (earlyView (d+1)) ∈ log ∧
    Query.reveal a (d+2) ∈ log

theorem prepend {ls : List (Query (User m))} (yes : RoundLogged a d ls)
    (q : Query (User m)) : RoundLogged a d (q :: ls) :=
  ⟨List.mem_cons_of_mem _ yes.1,List.mem_cons_of_mem _ yes.2.1,List.mem_cons_of_mem _ yes.2.2⟩

variable (D : Data (User m) (Draw P m q h) P (n+1)) (f : Transform (Draw P m q h) (n+1))
    (x : Draw P m q h) (t : Nat → Bits (n+1)) (w : Nat → Bool) (k : Nat)

local notation "I" => D.publicInputs x
local notation "act" => Common.Route.Adaptive.Prefix.actual D f x t w k
local notation "go" => follow D f x t w k

local notation "key" => D.initial x
local notation "feed" => signal D f x k

theorem log_step (a : User m) (d : Nat) (hs : Replies P m n)
    (next : Signal P n → Tail P m n) :
    ∃ ys, (go 0 (stage I a d) (Plan.ask (a := a) d next hs)).2.log =
      .update a (d+1) :: .compromise a (earlyView (d+1)) :: .reveal a (d+2) ::
        (go 0 (stage I a (d+1)) (next (feed a d) ys)).2.log := by
  have one : ((I).plain k (stage I a d) (.update a)).op = d+1 := by
    have p := (solo_leader I a d).member
    simp only [Public.Inputs.plain, stage, Public.Inputs.process, Option.isSome_iff_exists.mpr p,
      ↓reduceIte, Public.Group.issue, solo_rank]
  have two : ((I).plain k (posted I a d) (.compromise a)).seen = earlyView (d+1) :=
    solo_box I a (d+1)
  have leak := snap D f x t w k a d 0
  simp only [Plan.ask, follow, Request.cost, Nat.add_zero, move, leak.1, leak.2, answer,
    inspect, Transcript.record, Request.record, one, two]
  exact ⟨_,rfl⟩

variable (B : Plan P n a)

theorem log_after (r d : Nat) (ls : Inbox P n) (hs : Replies P m n)
    (i : Nat) (lo : d < i) (hi : i ≤ (B.resolve key (feed a) r d ls).early) :
    RoundLogged a i (go 0 (stage I a (d+1)) (B.after key r d ls hs)).2.log := by
  induction r generalizing d ls hs with
  | zero => exact (lo.not_ge hi).elim
  | succ r ih =>
    rw [Plan.after]
    rw [Plan.resolve] at hi
    split
    · rename_i cont
      rw [ite_eq_left cont] at hi
      obtain ⟨ys,eq⟩ := log_step D f x t w k a (d+1) hs
        (fun j ↦ B.after key r (d+1) (j::ls))
      rw [eq]
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact prepend (prepend (prepend (ih _ _ ys lt hi) _) _) _
    · rename_i stop
      rw [ite_eq_right stop] at hi
      exact (lo.not_ge hi).elim

theorem logged (i : Nat) (hi : i ≤ (chosen D f x k B).early) :
    RoundLogged a i ((D.derived f).game.run B.player k w (x,t)).log := by
  have eq := Common.Route.Adaptive.Prefix.Auto.run_eq D f x t w k B.player
  change RoundLogged a i (Public.visible ((D.derived f).game.run B.player k w (x,t))).log
  rw [← eq, Common.Route.Adaptive.Prefix.Auto.run, Plan.player, follow]
  apply prepend
  let ys : Replies P m n := [.inl (.ready key),.inl (.created a (key a))]
  change RoundLogged a i (go 0 (stage I a 0)
    (Plan.ask (a := a) 0 (fun j ↦ B.after key B.limit 0 [j]) ys)).2.log
  obtain ⟨hs,eq⟩ := log_step D f x t w k a 0 ys (fun j ↦ B.after key B.limit 0 [j])
  rw [eq]
  rcases Nat.eq_zero_or_pos i with rfl | lo
  · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact prepend (prepend (prepend (log_after D f x t w k B _ _ _ hs i lo hi) _) _) _

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
