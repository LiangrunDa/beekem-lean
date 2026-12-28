module

public import Proofs.BeeKEM.Security.CommonCostPrefixRun
public import Proofs.BeeKEM.Security.CommonAutoObserver
public import Proofs.BeeKEM.Security.SelectCostActorEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open Cost (Tick)
open Prefix.Meter (Driver)
open Select.Meter.Actor (Code)

variable {P : Suite} {m n q h u v : Nat} {X σ : Type}

structure Watch (P : Suite) (n m : Nat) (X : Type) where
  start : Initial P m → Tick X
  stop : X → Request (User m) → Tick Bool
  step : X → Request (User m) → Response P n m → Tick X

namespace Watch

variable (B : Watch P n m X)

def observer : Observer P n m X where
  start a := (B.start a).value
  stop z r := (B.stop z r).value
  step z r y := (B.step z r y).value

inductive Seen : Nat → X → Prop
  | start (a : Initial P m) : Seen 0 (B.start a).value
  | after {i : Nat} {z : X} {r : Request (User m)} (past : Seen i z)
      (continue_ : (B.stop z r).value = false) (y : Response P n m) :
      Seen (i+1) (B.step z r y).value

structure Within (fuel v : Nat) : Prop where
  start : ∀ a, (B.start a).steps ≤ v
  stop : ∀ i z, B.Seen i z → i < fuel → ∀ r, (B.stop z r).steps ≤ v
  step : ∀ i z, B.Seen i z → i < fuel → ∀ r, (B.stop z r).value = false →
    ∀ y, (B.step z r y).steps ≤ v

variable (mark : User m → Bool) (A : Code P m n σ)

def move (s : σ × X) : Tick (X ⊕ Request (User m)) :=
  let a := A.move s.1
  match a.value with
  | .inl _ => ⟨.inl s.2,a.steps+4⟩
  | .inr r =>
    let b := B.stop s.2 r
    ⟨if barrier mark r || b.value then .inl s.2 else .inr r,a.steps+b.steps+9⟩

def driver : Driver P n m X (σ × X) where
  boot keys :=
    let a := A.boot (.inl (.ready keys))
    let b := B.start keys
    ⟨(a.value,b.value),a.steps+b.steps+5⟩
  move := B.move mark A
  resume s r y :=
    let a := A.resume s.1 y
    let b := B.step s.2 r y
    ⟨(a.value,b.value),a.steps+b.steps+5⟩
  finish s := ⟨s.2,1⟩

theorem expand (d : Nat) (s : σ × X) :
    (B.driver mark A).expand d s =
      compile mark B.observer s.2 (A.compile d s.1) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    simp only [Driver.expand,Select.Meter.Actor.compile,driver,move]
    cases (A.move s.1).value with
    | inl => rfl
    | inr r =>
      simp only [compile,observer]
      by_cases cut : (barrier mark r || (B.stop s.2 r).value) = true
      · simp only [cut,↓reduceIte]
      · simp only [cut]
        exact congrArg (Guide.ask r) (funext fun y ↦
          ih ((A.resume s.1 y).value,(B.step s.2 r y).value))

theorem opening (d : Nat) :
    (B.driver mark A).opening d = Auto.opening mark B.observer (A.player d) := by
  funext a
  rw [Driver.opening,expand]
  rfl

theorem proceeds (s : σ × X) (r : Request (User m))
    (yes : (B.move mark A s).value = .inr r) :
    (A.move s.1).value = .inr r ∧ (B.stop s.2 r).value = false := by
  simp only [move] at yes
  cases eq : (A.move s.1).value with
  | inl => simp [eq] at yes
  | inr r' =>
    simp only [eq] at yes
    split at yes
    · contradiction
    · rename_i no
      cases yes
      exact ⟨rfl,(Bool.or_eq_false_iff.mp (Bool.not_eq_true _ |>.mp no)).2⟩

theorem reached {i : Nat} {s : σ × X} (ok : (B.driver mark A).Reached i s) :
    A.Reached i s.1 ∧ B.Seen i s.2 := by
  induction ok with
  | start a => exact ⟨.start _,.start _⟩
  | after _ ask y ih =>
    obtain ⟨move,pass⟩ := B.proceeds mark A _ _ ask
    exact ⟨.after ih.1 move y,.after ih.2 pass y⟩

theorem within (actor : A.Within q u) (watch : B.Within q v) :
    (B.driver mark A).Within q (u+v+9) where
  boot a := Nat.add_le_add (Nat.add_le_add (actor.boot _) (watch.start a)) (by decide : 5 ≤ 9)
  move i z seen room := by
    obtain ⟨active,old⟩ := B.reached mark A seen
    have ticks := actor.move i z.1 active room.le
    simp only [driver,move]
    cases (A.move z.1).value with
    | inl => exact Nat.add_le_add (ticks.trans (Nat.le_add_right _ _)) (by decide : 4 ≤ 9)
    | inr r => exact Nat.add_le_add_right (Nat.add_le_add ticks (watch.stop i _ old room r)) 9
  resume i z seen room r yes y := by
    obtain ⟨active,old⟩ := B.reached mark A seen
    obtain ⟨asked,ok⟩ := B.proceeds mark A z r yes
    exact Nat.add_le_add (Nat.add_le_add (actor.resume i _ r active room asked y)
      (watch.step i _ old room r ok y)) (by decide : 5 ≤ 9)
  finish _ _ := Nat.le_trans (by decide : 1 ≤ 9) (Nat.le_add_left _ _)

end Watch

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
