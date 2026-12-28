module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
namespace Driver

open Cost (Tick)

variable {u j : Nat}

def Ready (q u j : Nat) (next : Next P a) :=
  ∀ held, (next held).steps ≤ u ∧ (next held).value.Within u ∧ (next held).value.erase.Fits q j

def Good (q u : Nat) : Phase P m → Prop
  | .abort => True
  | .create _ next => Ready q u 0 next
  | .post _ j next | .snapshot _ j next => Ready q u j next
  | .send _ z => z.stage.budget ≤ q

variable (C : Program P m)

theorem start (ok : C.Valid q u) (x : Response (User m) P (n+1)) :
    Good q u (begin C x).value.1 ∧ (begin C x).value.2.seen.length = 1 := by
  unfold begin
  split
  · rename_i keys
    exact ⟨fun held ↦ ⟨(ok.speed keys held).1,(ok.speed keys held).2,ok.fits keys held⟩,rfl⟩
  · exact ⟨trivial,rfl⟩

theorem dispatch_good (c : Code P a) (ok : c.erase.Fits q j) (cheap : c.Within u)
    (ys : History P m n) :
    Good q u (dispatch C j ys c).value.1 ∧ (dispatch C j ys c).value.2.seen = ys := by
  cases c with
  | finish entry => exact ⟨ok,Machine.enter_seen _ _ _ _⟩
  | again next fee =>
    exact ⟨fun held ↦ ⟨(cheap held).1, (cheap held).2, ok held⟩,rfl⟩

theorem resume_good {s : State P m n} (good : Good q u s.1)
    (y : Response (User m) P (n+1)) :
    Good q u (resume C s y).value.1 ∧
      (resume C s y).value.2.seen = s.2.seen ++ [y] := by
  rcases s with ⟨mode,state⟩
  cases mode with
  | abort => exact ⟨trivial,rfl⟩
  | create | post => exact ⟨good,rfl⟩
  | snapshot b j next =>
    have ok := good (inspect y)
    exact dispatch_good C _ ok.2.2 ok.2.1 _
  | send => exact ⟨good,Machine.enter_seen _ _ _ _⟩

theorem reached (ok : C.Valid q u) {s : State P m n} (seen : (actor C n).Reached d s) :
    Good q u s.1 ∧ s.2.seen.length = d+1 := by
  induction seen with
  | start y => exact start C ok y
  | after previous ask y ih =>
    have next := resume_good C ih.1 y
    refine ⟨next.1, ?_⟩
    rw [show (actor C n).resume = resume C from rfl, next.2, List.length_append,
      List.length_singleton, ih.2]

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
