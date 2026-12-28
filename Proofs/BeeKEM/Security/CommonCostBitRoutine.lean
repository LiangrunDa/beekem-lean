module

public import Proofs.BeeKEM.Security.CommonCostBitSpot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured

open Live.Wave IdealSecret
open Wide.Select.Meter.Actor (BitReader)
open Adaptive.Continuation.Filtered (inspect same_play)

variable {U : Type} {n d q : Nat} (P : Suite)
    (rs : List (Request U)) (i : Nat) (axis : Fin n) (vote : Bool → Bool)

def routine : Machine.Routine U (Response U P n) where
  front := []
  extend _ := ⟨rs,rs.length+2⟩
  test ys :=
    let y := Machine.lookup ys i
    ⟨(y.value.bind readResult).any (fun z ↦ vote (z axis)),y.steps+5⟩

def actor := (reader U P i axis).proxy (Machine.code (routine P rs i axis vote)) 1

theorem test_value (ys : List (Response U P n)) :
    ((routine P rs i axis vote).test ys).value = inspect i (fun z ↦ vote (z axis)) ys := by
  simp only [routine,inspect,(Machine.lookup_ok ys i).1]

theorem compile (tail : List (Request U)) (ys : List (Response U P n))
    (room : tail.length ≤ q) (ready : ys.length ≤ i → d = 1) :
    (actor P rs i axis vote).compile q (d,⟨false,tail,ys⟩) =
      perform (fun hs ↦ .stop (inspect i (fun z ↦ vote (z axis)) hs)) tail ys := by
  induction tail generalizing q d ys with
  | nil =>
    cases q <;>
      simp only [actor,BitReader.proxy,Machine.code,Wide.Select.Meter.Actor.compile,
        Wide.Select.Meter.Actor.final,test_value,perform]
  | cons r tail ih =>
    cases q with
    | zero => simp at room
    | succ q =>
      let s : State U P n := ⟨false,r::tail,ys⟩
      refine congrArg (Strategy.ask r) (funext fun y ↦ ?_)
      let z := ((reader U P i axis).supply (d,s) (.inr r) y).value
      have step : (ys ++ [z.2]).length ≤ i → z.1 = 1 := by
        simp only [List.length_append,List.length_singleton]
        intro le
        exact (spare i axis s r y le).trans (ready (by omega))
      exact (ih (ys ++ [z.2]) (Nat.le_of_succ_le_succ room) step).trans
        (same_play (preserved i axis s r y vote ready))

theorem player (room : rs.length ≤ q) :
    (actor P rs i axis vote).player q = Growing.play rs (inspect i (fun z ↦ vote (z axis))) :=
  funext fun _ ↦ compile P rs i axis vote rs _ room (fun _ ↦ rfl)

theorem reads (room : rs.length ≤ q) :
    Public.ReadsBits (Growing.play (P := P) rs (inspect i (fun z ↦ vote (z axis)))) 1 := by
  rw [← player P rs i axis vote room]
  exact BitReader.reads _ _ _ _

def price (q : Nat) :=
  BitReader.extraCost 1 (5*(q+1)+3) (Machine.price q (3*(q+1)+7))

theorem within (room : rs.length ≤ q) (small : i ≤ q) :
    (actor P rs i axis vote).Within q (price q) := by
  have ordinary : Machine.Limit (routine P rs i axis vote) q (3*(q+1)+7) := by
    refine ⟨Nat.zero_le _,fun ys _ ↦ ?_,fun ys len ↦ ?_⟩
    · change rs.length+2 ≤ 3*(q+1)+7
      omega
    · change (Machine.lookup ys i).steps+5 ≤ 3*(q+1)+7
      have := (Machine.lookup_ok ys i).2
      omega
  have reading : (reader U P i axis).Within (5*(q+1)+3) := by
    have le : 5*(i+1)+3 ≤ 5*(q+1)+3 := by omega
    have old := reader_within U P i axis
    exact ⟨fun a u c ↦ (old.start a u c).trans le,fun a ↦ (old.query a).trans le,
      fun a b ↦ (old.record a b).trans le,fun a ↦ (old.finish a).trans le⟩
  exact BitReader.within _ _ reading (Machine.within _ ordinary) 1

theorem price_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ price (q z)) :=
  let len := pq.add (PolyBound.const 1)
  BitReader.extra_poly (PolyBound.const 1)
    (((PolyBound.const 5).mul len).add (PolyBound.const 3))
    (Machine.price_poly pq (((PolyBound.const 3).mul len).add (PolyBound.const 7)))

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Measured
