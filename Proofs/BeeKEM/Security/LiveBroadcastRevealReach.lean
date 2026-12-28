module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

namespace Driver

open Common.Route (Initial)
open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {u r l : Nat}

variable (C : Program P n m)

def Good (q : Nat) : Phase P m n → Prop
  | .abort | .create _ => True
  | .post _ r d ls | .snapshot _ r d ls | .reveal _ r d ls _ =>
    ls.length = d ∧ d+r = C.step.limit
  | .send _ z => z.stage.budget ≤ q

theorem start (q : Nat) (x : Reply P m n) :
    Good C q (begin x).value.1 ∧ (begin x).value.2.seen.length ≤ 1 := by
  unfold begin
  split <;> exact ⟨trivial,le_rfl⟩

variable (ok : C.step.erase.Fits q)
include ok

theorem finish_good (pk : Initial P m) (d : Nat) (ls : Inbox P n) (ys : Replies P m n)
    (len : ls.length = d+1) (bound : d ≤ C.step.limit) :
    Good C q (finish C pk d ls ys).value.1 ∧ (finish C pk d ls ys).value.2.seen = ys :=
  ⟨(Nat.le_add_right _ _).trans (ok pk ls d len bound),Machine.enter_seen _ _ _ _⟩

theorem dispatch_good (pk : Initial P m) (r d : Nat) (ls : Inbox P n) (ys : Replies P m n)
    (len : ls.length = d+1) (bound : d+r = C.step.limit) :
    Good C q (dispatch C pk r d ls ys).value.1 ∧ (dispatch C pk r d ls ys).value.2.seen = ys := by
  cases r with
  | zero => exact finish_good C ok pk d ls ys len bound.le
  | succ r =>
    simp only [dispatch]
    split
    · exact ⟨⟨len,by omega⟩,rfl⟩
    · exact finish_good C ok pk d ls ys len (by omega)

theorem resume_good {s : State P m n} (good : Good C q s.1) (y : Reply P m n) :
    Good C q (resume C s y).value.1 ∧
      (resume C s y).value.2.seen.length ≤ s.2.seen.length + 1 := by
  rcases s with ⟨mode,state⟩
  have len : (state.seen ++ [y]).length ≤ state.seen.length+1 := by simp
  cases mode with
  | abort => exact ⟨trivial,len⟩
  | create => exact ⟨⟨rfl,Nat.zero_add _⟩,len⟩
  | post | snapshot => exact ⟨good,len⟩
  | reveal pk r d ls pairs =>
    have stay := dispatch_good C ok pk r d ((pairs,inspect y)::ls) state.seen
      (congrArg Nat.succ good.1) good.2
    exact ⟨stay.1,(congrArg List.length stay.2).le.trans (Nat.le_succ _)⟩
  | send =>
    refine ⟨good,?_⟩
    rename_i b z
    change ((Machine.code (routine C z)).resume state y).value.seen.length ≤ _
    rw [show ((Machine.code (routine C z)).resume state y).value.seen = state.seen ++ [y] from
      Machine.enter_seen _ _ _ _]
    exact len

theorem reached {s : State P m n} (seen : (actor C).Reached d s) :
    Good C q s.1 ∧ s.2.seen.length ≤ d+1 := by
  induction seen with
  | start y => exact start C q y
  | after previous ask y ih =>
    have next := resume_good C ok ih.1 y
    exact ⟨next.1,next.2.trans (Nat.succ_le_succ ih.2)⟩

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
