module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

open Proofs.BeeKEM.Security.Batch (Pair)
open Common.Route (Initial)

abbrev Signal (P : Suite) (n : Nat) := List (Pair P) × Option (Bits (n+1))
abbrev Inbox (P : Suite) (n : Nat) := List (Signal P n)
abbrev Replies (P : Suite) (m n : Nat) := List (Response (User m) P (n+1))

def inspect : Response (User m) P (n+1) → Option (Bits (n+1))
  | .inr p => p
  | _ => none

structure Plan (P : Suite) (n : Nat) (a : User m) where
  limit : Nat
  more : Initial P m → Inbox P n → Bool
  close : Initial P m → Inbox P n → End a
  vote : Bool → Bool

namespace Plan

variable (B : Plan P n a) (keys : Initial P m)

def Fits (q : Nat) := ∀ reg xs d, xs.length = d+1 → d ≤ B.limit →
  ((B.close reg xs).stage d).budget + (d+1) ≤ q

def ask (d : Nat) (next : Signal P n → Replies P m n → Strategy (User m) (Response (User m) P (n+1)))
    (ys : Replies P m n) : Strategy (User m) (Response (User m) P (n+1)) :=
  .ask (.update a) fun y ↦ .ask (.compromise a) fun z ↦
    .ask (.reveal a (d+2)) fun b ↦ next (Warm.inspect z, inspect b) (ys ++ [y,z])

def endAt (d : Nat) (ls : Inbox P n) : Outcome a := ⟨d,B.close keys ls⟩

def after : Nat → Nat → Inbox P n → Wave.Tail (User m) P (n+1)
  | 0,d,ls => (B.endAt keys d ls).tail B.vote d
  | r+1,d,ls =>
    if B.more keys ls then
      ask (a := a) (d+1) fun i ↦ after r (d+1) (i :: ls)
    else (B.endAt keys d ls).tail B.vote d

def player : Player P (n+1) m
  | .inl (.ready reg) => .ask (.create a []) fun y ↦
    ask (a := a) 0 (fun i ↦ B.after reg B.limit 0 [i]) [.inl (.ready reg),y]
  | _ => .stop false

variable (signals : Nat → Signal P n)

def resolve : Nat → Nat → Inbox P n → Outcome a
  | 0,d,ls => B.endAt keys d ls
  | r+1,d,ls =>
    if B.more keys ls then resolve r (d+1) (signals (d+1) :: ls)
    else B.endAt keys d ls

def result := B.resolve keys signals B.limit 0 [signals 0]

theorem advances (r d : Nat) (ls : Inbox P n) :
    d ≤ (B.resolve keys signals r d ls).early := by
  induction r generalizing d ls with
  | zero => exact le_rfl
  | succ r ih =>
    rw [resolve]
    split
    · exact (Nat.le_succ d).trans (ih _ _)
    · exact le_rfl

variable (ok : B.Fits q)
include ok

theorem enough (r d : Nat) (ls : Inbox P n) (len : ls.length = d+1) (room : d+r ≤ B.limit) :
    let z := B.resolve keys signals r d ls
    z.stage.budget + (z.early+1) ≤ q := by
  induction r generalizing d ls with
  | zero => exact ok keys ls d len room
  | succ r ih =>
    rw [resolve]
    split
    · exact ih (d+1) _ (congrArg Nat.succ len) (by omega)
    · exact ok keys ls d len (by omega)

theorem result_fits :
    (B.result keys signals).stage.budget + ((B.result keys signals).early+1) ≤ q :=
  B.enough keys signals ok _ _ _ rfl (Nat.zero_add _).le

include keys in
theorem before (d : Nat) (ls : Inbox P n) (len : ls.length = d+1) (room : d ≤ B.limit) :
    3*d+4 ≤ q+1 := by
  let z := B.endAt keys d ls
  have cost : z.first.length + z.cap ≤ z.stage.budget + 1 := z.cost
  rw [z.split (d := d) le_rfl, List.length_append, Warm.front_length] at cost
  have fit : z.stage.budget + (d+1) ≤ q := ok keys ls d len room
  omega

theorem terminal (d : Nat) (ls : Inbox P n) (len : ls.length = d+1) (room : d ≤ B.limit)
    (hs : Replies P m n) :
    ((B.endAt keys d ls).tail B.vote d hs).Within (q+1-(3*d+4)) := by
  have fit := ok keys ls d len room
  have lim : (B.endAt keys d ls).stage.budget ≤ q-(d+1) :=
    Nat.le_sub_of_add_le fit
  rw [show q+1-(3*d+4) = q-(d+1)+1-(2*d+3) by omega]
  exact Warm.Outcome.tail_within B.vote _ le_rfl lim hs

theorem limit_after (r d : Nat) (ls : Inbox P n) (len : ls.length = d+1) (room : d+r ≤ B.limit)
    (hs : Replies P m n) :
    (B.after keys r d ls hs).Within (q+1-(3*d+4)) := by
  induction r generalizing d ls hs with
  | zero => exact B.terminal keys ok d ls len room hs
  | succ r ih =>
    rw [after]
    split
    · have bound := B.before keys ok (d+1) (([],none)::ls) (congrArg Nat.succ len) (by omega)
      rw [show q+1-(3*d+4) = q+1-(3*(d+1)+4)+3 by omega]
      exact fun y z b ↦ ih (d+1) ((Warm.inspect z,inspect b)::ls) (congrArg Nat.succ len)
        (by omega) (hs ++ [y,z])
    · exact B.terminal keys ok d ls len (by omega) hs

theorem limit_player : Game.QueryBound B.player (q+1) := by
  intro hello
  unfold player
  split
  · rename_i keys
    have bound := B.before keys ok 0 [([],none)] rfl (Nat.zero_le _)
    rw [show q+1 = q+1-(3*0+4)+4 by omega]
    exact fun _ _ _ _ ↦ B.limit_after keys ok B.limit 0 _ rfl (Nat.zero_add _).le _
  · trivial

end Plan
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
