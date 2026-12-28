module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealFamily
public import Proofs.BeeKEM.Security.CommonCostAutoActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

open Cost (Tick)
open Common.Route (Initial)
open Common.Route.Adaptive.Prefix

variable {u : Nat}

structure Timed (P : Suite) (n : Nat) (a : User m) where
  limit : Nat
  more : Initial P m → Inbox P n → Tick Bool
  close : Initial P m → Inbox P n → Tick (End a)
  vote : Bool → Bool

namespace Timed

variable (T : Timed P n a)

def erase : Plan P n a :=
  ⟨T.limit,fun pk xs ↦ (T.more pk xs).value,fun pk xs ↦ (T.close pk xs).value,T.vote⟩

structure Fits (q u : Nat) : Prop where
  queries : T.erase.Fits q
  cost : ∀ pk xs, xs.length ≤ q+1 →
    (T.more pk xs).steps + (T.close pk xs).steps ≤ u

def price (m q u : Nat) := u + (q+1) + (m+1) + 20

theorem poly {m q u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (u z)) :=
  ((pu.add (pq.add (PolyBound.const 1))).add (pm.add (PolyBound.const 1))).add (PolyBound.const 20)

def charge (z : Trace P n m) (r : Request (User m))
    (y : Live.Wave.Response (User m) P (n+1)) : Nat :=
  match r with
  | .reveal .. =>
    let ls := (z.pending, inspect y) :: z.previous
    let result := T.close z.registry ls
    (T.more z.registry ls).steps + result.steps + z.previous.length +
      result.value.others.length + 20
  | _ => 4

def watch : Auto.Meter.Watch P (n+1) m (Trace P n m) where
  start pk := ⟨Plan.start a pk,6⟩
  stop z _ := ⟨z.done,2⟩
  step z r y := ⟨T.erase.observe.step z r y,T.charge z r y⟩

theorem observer : T.watch.observer = T.erase.observe := rfl

theorem size (s : End a) : s.others.length ≤ m+1 := by
  have h := s.distinct.length_le_card
  simp only [List.length_cons,Fintype.card_fin] at h
  omega

theorem width {z : Trace P n m} (seen : T.watch.Seen j z) : z.previous.length ≤ j := by
  induction seen with
  | start => exact Nat.zero_le _
  | @after i z r _ _ y ih =>
    cases r <;> first | exact Nat.succ_le_succ ih | exact Nat.le.step ih

theorem within (ok : T.Fits q u) : T.watch.Within (q+1) (price m q u) := by
  refine ⟨fun _ ↦ ?_, fun _ _ _ _ _ ↦ ?_, ?_⟩
  · change 6 ≤ _
    unfold price
    omega
  · change 2 ≤ _
    unfold price
    omega
  · intro i z seen before r _ y
    change T.charge z r y ≤ _
    have bound := T.width seen
    unfold charge price
    split
    · let ls := (z.pending, inspect y) :: z.previous
      have a := ok.cost z.registry ls (Nat.succ_le_succ (bound.trans (Nat.le_of_lt_succ before)))
      have b := size (T.close z.registry ls).value
      dsimp only
      unfold ls at a b
      omega
    · omega

end Timed

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
