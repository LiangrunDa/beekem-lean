module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmDriver

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
namespace Driver

open Cost (Tick)

variable {u j : Nat}

variable (C : Program P m)

theorem compile_send (z : Outcome a) (f : Nat) (s : Store P m n) :
    (actor C n).compile f (.send a z,s) =
      (Machine.code (routine C n z)).compile f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    rw [Meter.Actor.compile, Meter.Actor.compile]
    have same : ((actor C n).move (.send a z, s)).value =
        ((Machine.code (routine C n z)).move s).value := rfl
    rw [same]
    split
    · rfl
    · exact congrArg (Strategy.ask _) (funext fun _ ↦ ih _)

theorem compile_dispatch (c : Code P a) (ys : History P m n)
    {f : Nat} (fits : c.erase.Fits q d) (room : q+1 ≤ f + (2*d+3)) :
    (actor C n).compile f (dispatch C d ys c).value =
      c.erase.run C.vote d ys := by
  induction c generalizing d f ys with
  | finish entry =>
    let z : Outcome a := ⟨d, entry⟩
    have len := z.cost.trans (Nat.succ_le_succ fits)
    rw [z.split (d := d) le_rfl, List.length_append, front_length] at len
    change (actor C n).compile f
        (.send a z, (Machine.enter (routine C n z) true (z.rest d) ys).value) =
      z.tail C.vote d ys
    rw [compile_send]
    exact Machine.compiled_front (routine C n z) (z.rest d) ys (z.extensions P n C.vote)
      (by omega)
  | again next fee ih =>
    have enough := (next []).erase.budget (fits [])
    obtain ⟨f,rfl⟩ : ∃ i, f = i+2 := ⟨f-2, by omega⟩
    change Strategy.ask (.update a) (fun y ↦ Strategy.ask (.compromise a) (fun z ↦
      (actor C n).compile f (dispatch C (d+1) ((ys ++ [y]) ++ [z]) (next (inspect z))).value)) = _
    rw [Code.erase, Rule.run]
    apply congrArg (Strategy.ask _)
    funext y
    apply congrArg (Strategy.ask _)
    funext z
    rw [List.append_assoc]
    exact ih _ _ (fits _) (by omega)

theorem compiled (fit : C.opening.Fits q) (n : Nat) :
    (actor C n).player (q+1) = C.opening.act n := by
  funext hello
  rw [Meter.Actor.player]
  change (actor C n).compile (q+1) (begin C hello).value = player n C.opening.plan C.vote hello
  unfold begin
  split
  · rename_i pk
    have enough := (C.start pk []).value.erase.budget (fit pk [])
    obtain ⟨f,eq⟩ : ∃ i, q+1 = i+3 := ⟨q-2, by omega⟩
    rw [eq]
    change Strategy.ask (.create C.founder []) (fun x ↦ Strategy.ask (.update C.founder)
      (fun y ↦ Strategy.ask (.compromise C.founder) (fun z ↦ (actor C n).compile f
        (dispatch C 0 [.inl (.ready pk),x,y,z] (C.start pk (inspect z)).value).value))) = _
    rw [player]
    refine congrArg (Strategy.ask _) (funext fun _ ↦ congrArg (Strategy.ask _)
      (funext fun _ ↦ congrArg (Strategy.ask _) (funext fun z ↦ ?_)))
    exact compile_dispatch C _ _ (fit pk (inspect z)) (by omega)
  · rename_i _ stop
    unfold player
    split
    · rename_i pk
      exact (stop pk rfl).elim
    · rfl

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
