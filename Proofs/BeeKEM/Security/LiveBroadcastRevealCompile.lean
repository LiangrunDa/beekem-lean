module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealDriver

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

theorem compile_send (z : Outcome a) (fuel : Nat) (s : Store P m n) :
    (actor C).compile fuel (.send a z,s) = (Machine.code (routine C z)).compile fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [Meter.Actor.compile,Meter.Actor.compile]
    have eq : ((actor C).move (.send a z,s)).value = ((Machine.code (routine C z)).move s).value := rfl
    rw [eq]
    split
    · rfl
    · exact congrArg (Strategy.ask _) (funext fun _ ↦ ih _)

variable (ok : C.step.erase.Fits q)

include ok

theorem compile_finish (pk : Initial P m) (d : Nat) (ls : Inbox P n) (hs : Replies P m n)
    (len : ls.length = d+1) (bound : d ≤ C.step.limit) {fuel : Nat}
    (room : q+1 ≤ fuel + (3*d+4)) :
    (actor C).compile fuel (finish C pk d ls hs).value =
      (C.step.erase.endAt pk d ls).tail C.step.vote d hs := by
  let z := C.step.erase.endAt pk d ls
  have fit : z.stage.budget + (d+1) ≤ q := ok pk ls d len bound
  have cost := z.cost
  rw [z.split (d := d) le_rfl,List.length_append,Warm.front_length] at cost
  change (actor C).compile fuel
      (.send C.founder z,(Machine.enter (routine C z) true (z.rest d) hs).value) = _
  rw [compile_send]
  exact Machine.compiled_front (routine C z) (z.rest d) hs (z.extensions P n C.step.vote)
    (by omega)

theorem compile_dispatch (pk : Initial P m) (r d : Nat) (ls : Inbox P n) (hs : Replies P m n)
    (len : ls.length = d+1) (bound : d+r ≤ C.step.limit) {fuel : Nat}
    (room : q+1 ≤ fuel + (3*d+4)) :
    (actor C).compile fuel (dispatch C pk r d ls hs).value = C.step.erase.after pk r d ls hs := by
  induction r generalizing d ls hs fuel with
  | zero => exact compile_finish C ok pk d ls hs len bound room
  | succ r ih =>
    cases next : (C.step.more pk ls).value with
    | false =>
      have stop : C.step.erase.more pk ls = false := next
      simp only [dispatch,Plan.after,next,stop,Bool.false_eq_true,↓reduceIte]
      exact compile_finish C ok pk d ls hs len (by omega) room
    | true =>
      have cont : C.step.erase.more pk ls = true := next
      have enough := C.step.erase.before pk ok (d+1) (([],none)::ls) (congrArg Nat.succ len)
        (show d+1 ≤ C.step.limit from by omega)
      obtain ⟨f,rfl⟩ : ∃ i, fuel = i+3 := ⟨fuel-3, by omega⟩
      simp only [dispatch,Plan.after,next,cont,↓reduceIte]
      change Strategy.ask (.update C.founder) (fun y ↦ Strategy.ask (.compromise C.founder)
        (fun z ↦ Strategy.ask (.reveal C.founder (d+1+2)) fun b ↦
          (actor C).compile f (dispatch C pk r (d+1)
            ((Warm.inspect z,inspect b)::ls) ((hs ++ [y]) ++ [z])).value)) = _
      unfold Plan.ask
      refine congrArg (Strategy.ask _) (funext fun y ↦ congrArg (Strategy.ask _)
        (funext fun z ↦ congrArg (Strategy.ask _) (funext fun b ↦ ?_)))
      rw [List.append_assoc]
      exact ih (d+1) ((Warm.inspect z,inspect b)::ls) (hs ++ [y,z])
        (congrArg Nat.succ len) (by omega) (by omega)

theorem compiled : (actor C).player (q+1) = C.step.erase.player := by
  funext hello
  rw [Meter.Actor.player]
  change (actor C).compile (q+1) (begin hello).value = _
  unfold begin
  split
  · rename_i pk
    have enough := C.step.erase.before pk ok 0 [([],none)] rfl (Nat.zero_le _)
    obtain ⟨f,eq⟩ : ∃ i, q+1 = i+4 := ⟨q-3, by omega⟩
    rw [eq]
    change Strategy.ask (.create C.founder []) (fun x ↦ Strategy.ask (.update C.founder)
      (fun y ↦ Strategy.ask (.compromise C.founder) (fun z ↦
        Strategy.ask (.reveal C.founder 2) fun b ↦ (actor C).compile f
          (dispatch C pk C.step.limit 0 [(Warm.inspect z,inspect b)]
            [.inl (.ready pk),x,y,z]).value))) = _
    rw [Plan.player]
    unfold Plan.ask
    refine congrArg (Strategy.ask _) (funext fun _ ↦ congrArg (Strategy.ask _)
      (funext fun _ ↦ congrArg (Strategy.ask _) (funext fun _ ↦
        congrArg (Strategy.ask _) (funext fun _ ↦ ?_))))
    exact compile_dispatch C ok _ _ _ _ _ rfl (Nat.zero_add _).le (by omega)
  · rename_i _ stop
    unfold Plan.player
    split
    · rename_i pk
      exact (stop pk rfl).elim
    · rfl

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
