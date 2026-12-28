module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerFamily
public import Proofs.BeeKEM.Security.PhaseLocalCyclesBallot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open HeldOut (Trace)
open IdealSecret SingleChallenge
open Cost (Tick)
open LocalCycles (pattern names Reached choices)
open LocalCycles.Meter

variable {m n k q p d : Nat} {P : Suite} {Ω : Type}

structure Team (m : Nat) where
  first : User m
  second : User m
  guests : List (User m)
  good : (first :: second :: guests).Nodup
  wait : Nat
  rounds : Nat

def Team.people (t : Team m) := t.first :: t.second :: t.guests

def Team.requests (t : Team m) :=
  LocalCycles.cost t.guests.length t.wait t.rounds

def Team.pick (t : Team m) (n : Nat) := Binary.picker t.first t.second t.guests n

def Team.pass (t : Team m) (k : Nat) : Prop := t.rounds = 0 ∨ 0 < k ∧ k ≤ t.wait

structure Ballot (P : Suite) (n m : Nat) where
  start : Live.Wave.Response (User m) P (n+1) → Tick (Team m)

namespace Ballot

variable (B : Ballot P n m)

def initPrice (m n : Nat) := (m+1)*(4*(n+1)+4)+8

def dispatch : Dispatch P (n+1) m where
  issue y :=
    let t := (B.start y).value
    ⟨Binary.program P n t.good t.wait t.rounds,(B.start y).steps+initPrice m n⟩

def Fits (q p : Nat) : Prop :=
  ∀ y, (B.start y).steps ≤ p ∧ (B.start y).value.requests ≤ q

def price (m n q p : Nat) := p+initPrice m n+Binary.allowance m n q

theorem price_poly {m n q p : Nat → Nat} (pm : PolyBound m) (pn : PolyBound n)
    (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (n z) (q z) (p z)) :=
  (pp.add (((pm.add (PolyBound.const 1)).mul (((PolyBound.const 4).mul
      (pn.add (PolyBound.const 1))).add (PolyBound.const 4))).add (PolyBound.const 8))).add
    (Binary.allowance_poly pm pn pq)

theorem bounded (ok : B.Fits q p) : B.dispatch.Fits q (price m n q p) := by
  intro y
  let t := (B.start y).value
  obtain ⟨time,len⟩ := ok y
  have fast := Binary.within P n t.good t.wait t.rounds len
  refine ⟨(Nat.add_le_add_right time (initPrice m n)).trans (Nat.le_add_right _ _),fast.1,?_⟩
  intro h le
  have fee := Nat.le_add_left (Binary.allowance m n q) (p+initPrice m n)
  exact ⟨((fast.2 h le).1.trans fee),((fast.2 h le).2.trans fee)⟩

variable (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1)) (k : Nat)
    (x : Ω) (ys : Nat → Bits (n+1))

def team (x : Ω) : Team m := (B.start (.inl (.ready (D.initial x)))).value

def play (x : Ω) (ys : Nat → Bits (n+1)) : Trace m :=
  (D.derived f).game.run B.dispatch.player k (fun _ ↦ false) (x,ys)

theorem play_eq :
    let t := B.team D x
    B.play D f k x ys = (D.derived f).game.run
      (LocalCycles.lottery t.first t.second t.guests t.wait t.rounds (t.pick (n+1))
        (fun v ↦ v 0)) k (fun _ ↦ false) (x,ys) := by
  let t := B.team D x
  unfold play
  rw [Dispatch.play]
  change (D.derived f).game.run
    (Binary.program P n t.good t.wait t.rounds).player k _ (x,ys) = _
  rw [Binary.value]
  rfl

theorem reached :
    let t := B.team D x
    let T := B.play D f k x ys
    Reached t.first t.second t.guests t.wait (choices (t.pick (n+1)) ys 0 t.rounds) T ∧
      T.guess = ys t.rounds 0 := by
  let t := B.team D x
  rw [play_eq]
  exact LocalCycles.ideal_path k ys t.wait t.rounds (t.pick (n+1)) (fun v ↦ v 0) t.good D f x

theorem accepted_iff :
    Game.Accept k true (B.play D f k x ys) ↔
      (B.team D x).pass k ∧ ys (B.team D x).rounds 0 = true := by
  let t := B.team D x
  rw [play_eq]
  exact LocalCycles.accepted_iff D f t.good k t.wait t.rounds (t.pick (n+1)) (fun v ↦ v 0) x ys

theorem names_iff (who : Nat → User m) :
    let t := B.team D x
    names (B.play D f k x ys) = pattern t.rounds who ↔
      ∀ j < t.rounds, (t.pick (n+1) (ys j)).val = who j := by
  rw [(B.reached D f k x ys).1.names_eq]
  exact LocalCycles.selected_iff _ _ _ _

end Ballot

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
