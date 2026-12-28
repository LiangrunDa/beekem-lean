module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Pack (throughRow Serial)
open Phase.LocalCycles (policy)
open Phase.Renew (chosen read)
open IdealSecret SingleChallenge

variable {m q k n c e lo hi : Nat} {i : Wide.Slot q}
    {x y t : Trace m} {u : User m} {qs ys : List (Query (User m))}
open Wide.Select.Meter (Actor)
open LocalCycles.Meter (Program Cursor)
open Cost (Tick)

structure Dispatch (P : Suite) (n m : Nat) where
  issue : Live.Wave.Response (User m) P n → Tick (Program P n m)

abbrev Memory (P : Suite) (n m : Nat) := Program P n m × Cursor P n m

namespace Dispatch

variable {P : Suite} {d u : Nat} (D : Dispatch P n m)

def player : Wide.Player P n m := fun a ↦ (D.issue a).value.player a

def machine : Actor.Code P m n (Memory P n m) where
  boot a :=
    let chosen := D.issue a
    let init := chosen.value.machine.boot a
    ⟨(chosen.value,init.value),chosen.steps+init.steps+4⟩
  move s :=
    let out := s.1.machine.move s.2
    ⟨out.value,out.steps+3⟩
  resume s y :=
    let after := s.1.machine.resume s.2 y
    ⟨(s.1,after.value),after.steps+4⟩

theorem routes : Routes D.player :=
  fun y rs b path ↦ routes_program (D.issue y).value y rs b path

theorem agree (A : Program P n m) (s : Cursor P n m) (q : Nat) :
    D.machine.compile q (A,s) = A.machine.compile q s := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    simp only [Actor.compile,machine]
    cases A.machine.move s |>.value with
    | inl => rfl
    | inr => exact congrArg (Strategy.ask _) (funext fun _ ↦ ih _)

theorem follows {s : Memory P n m} (reach : D.machine.Reached d s) :
    ∃ y, s.1 = (D.issue y).value ∧ s.1.machine.Reached d s.2 := by
  induction reach with
  | start y => exact ⟨y,rfl,.start y⟩
  | after _ ask y ih =>
    obtain ⟨a,h,old⟩ := ih
    exact ⟨a,h,.after old ask y⟩

def Fits (q u : Nat) : Prop :=
  ∀ y, (D.issue y).steps ≤ u ∧ (D.issue y).value.Within q u

def cost (q u : Nat) := u + LocalCycles.Meter.price q u + 6

theorem cost_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (q z) (u z)) :=
  (pu.add (LocalCycles.Meter.price_poly pq pu)).add (PolyBound.const 6)

variable {D}

theorem Fits.player (ok : D.Fits q u) : D.machine.player q = D.player := by
  funext y
  change D.machine.compile q ((D.issue y).value, ((D.issue y).value.machine.boot y).value) = _
  rw [D.agree]
  exact congrFun ((D.issue y).value.machine_player (ok y).2.1) y

theorem Fits.within (ok : D.Fits q u) : D.machine.Within q (cost q u) := by
  constructor
  · intro y
    obtain ⟨time,run⟩ := ok y
    have fee := run.actor.boot y
    exact (Nat.add_le_add_right (Nat.add_le_add time fee) 4).trans
      (Nat.add_le_add_left (by decide : 4 ≤ 6) _)
  · intro j s reach len
    obtain ⟨a,eq,trace⟩ := D.follows reach
    have fast : s.1.Within q u := eq.symm ▸ (ok a).2
    have fee := fast.actor.move j s.2 trace len
    change (s.1.machine.move s.2).steps+3 ≤ cost q u
    unfold cost
    omega
  intro j s r reach len ask y
  obtain ⟨a,eq,trace⟩ := D.follows reach
  have fast : s.1.Within q u := eq.symm ▸ (ok a).2
  have fee := fast.actor.resume j s.2 r trace len ask y
  change (s.1.machine.resume s.2 y).steps+4 ≤ cost q u
  unfold cost
  omega

theorem play (D : Dispatch P n m) {Ω : Type} (G : Data (User m) Ω P n)
    (f : Transform Ω n) (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    let C := (D.issue (.inl (.ready (G.initial ω.1)))).value
    (G.derived f).game.run D.player k w ω = (G.derived f).game.run C.player k w ω := rfl

theorem safe_iff (D : Dispatch P n m) {Ω : Type} (G : Data (User m) Ω P n)
    (f : Transform Ω n) (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    let C := (D.issue (.inl (.ready (G.initial ω.1)))).value
    let T := (G.derived f).game.run D.player k w ω
    challengeCount T.log = C.rounds + 1 ∧
      (BeePred T.dag k T.log ↔ C.rounds = 0 ∨ 0 < k ∧ k ≤ C.wait) := by
  let C := (D.issue (.inl (.ready (G.initial ω.1)))).value
  exact LocalCycles.count_safe C.good C.wait C.rounds C.pick C.judge G f k w ω

end Dispatch

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
