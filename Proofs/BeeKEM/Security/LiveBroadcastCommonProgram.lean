module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Machine

variable [DecidableEq U] (P : Suite) (n : Nat)
    (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (vote : Bool → Bool)

def routine : Routine U (Response U P (n+1)) where
  front := Adaptive.initial a b xs p watch
  extend hs := build r (readBit a b xs p watch hs) (a :: b :: xs)
  test hs := (readBit a b xs p watch hs a).map vote

def run := code (routine P n a b xs p r watch vote)

def strategy :=
  group a b xs p watch
    (decideGroup a b xs p watch r (independently (n := n) a b xs))
    (fun hs : List (Response U P (n+1)) ↦ vote (independently a b xs (codes a b xs p watch hs) a))

theorem correct :
    Implements (routine P n a b xs p r watch vote) a b xs p watch
      (decideGroup a b xs p watch r (independently a b xs))
      (fun hs ↦ vote (independently a b xs (codes a b xs p watch hs) a)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hs
    simp only [routine, build_value, readBit_value]
    rfl
  · intro hs
    simp only [routine, Cost.Tick.map, readBit_value]

variable {q : Nat} (room : Broadcast.capacity xs.length p r + 1 ≤ q)
include room

theorem run_player : (run P n a b xs p r watch vote).player q =
    strategy P n a b xs p r watch vote :=
  (correct P n a b xs p r watch vote).player room

def total (more r q : Nat) :=
  price q (buildPrice (more+2) r (readPrice more q) + readPrice more q + 1)

theorem run_within :
    (run P n a b xs p r watch vote).Within q (total xs.length r q) := by
  apply (correct P n a b xs p r watch vote).within room
  · intro hs len
    have cap := build_bound r (readBit a b xs p watch hs) (a :: b :: xs)
      (fun u ↦ readBit_steps a b xs p watch hs u len)
    exact cap.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))
  · intro hs len
    exact Nat.add_le_add_right ((readBit_steps a b xs p watch hs a len).trans
      (Nat.le_add_left _ _)) 1

omit room in
theorem total_poly {m r q : Nat → Nat} (pm : PolyBound m) (pr : PolyBound r) (pq : PolyBound q) :
    PolyBound (fun z ↦ total (m z) (r z) (q z)) := by
  have read := read_poly pm pq
  exact price_poly pq (((build_poly (pm.add (PolyBound.const 2)) pr read).add read).add
    (PolyBound.const 1))

omit [DecidableEq U] room in
theorem run_policy {m : Nat} {a b : User m} {xs : List (User m)} (good : (a :: b :: xs).Nodup)
    (bound : Broadcast.capacity xs.length p r + 1 ≤ q) :
    Policy a p xs.length ((run P n a b xs p r watch vote).player q) := by
  rw [run_player _ _ _ _ _ _ _ _ _ bound]
  exact group_policy _ _ _ _ good

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
