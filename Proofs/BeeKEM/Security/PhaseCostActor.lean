module

public import Proofs.BeeKEM.Security.PhaseCostState
public import Proofs.BeeKEM.Security.SelectCostActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open Cost (Tick)
open Wide.Select.Meter (Actor)

structure Link (U : Type) (P : Suite) (n : Nat) where
  send : Nat → Request U → Tick (Request U)
  respond : Nat → Request U → Answer U P n → Tick (Answer U P n)

variable {U σ : Type} [DecidableEq U] {P : Suite} {n d q u v : Nat}
    (k : Nat) (L : Link U P n) (A : Actor U (Answer U P n) σ)

structure Link.Within (u : Nat) : Prop where
  send : ∀ j r, (L.send j r).steps ≤ u
  respond : ∀ j r y, (L.respond j r y).steps ≤ u

def action (s : State U P σ) : Tick (Bool ⊕ Request U) :=
  let a := A.move s.body
  match a.value with
  | .inl b =>
    let final := finish s k b
    ⟨.inl final.value,a.steps+final.steps+4⟩
  | .inr r =>
    let out := L.send s.calls r
    ⟨.inr out.value,a.steps+out.steps+4⟩

def answer (s : State U P σ) (y : Answer U P n) : Tick (State U P σ) :=
  let a := A.move s.body
  match a.value with
  | .inl _ => ⟨s,a.steps+2⟩
  | .inr r =>
    let input := L.respond s.calls r y
    let body := A.resume s.body input.value
    let t := step s r y body.value
    ⟨t.value,a.steps+input.steps+body.steps+t.steps+6⟩

def compose : Actor U (Answer U P n) (State U P σ) where
  boot y :=
    let z := A.boot y
    ⟨pack z.value none [] 0,z.steps+5⟩
  move := action k L A
  resume := answer L A

theorem original {s : State U P σ} {r : Request U}
    (asked : ((compose k L A).move s).value = .inr r) :
    ∃ req, (A.move s.body).value = .inr req := by
  cases eq : (A.move s.body).value with
  | inl b => simp [compose,action,eq] at asked
  | inr req => exact ⟨req,rfl⟩

theorem answered (s : State U P σ) {r : Request U} (eq : (A.move s.body).value = .inr r)
    (y : Answer U P n) :
    ((compose k L A).resume s y).value =
      (step s r y (A.resume s.body (L.respond s.calls r y).value).value).value := by
  simp only [compose,answer,eq]

theorem reached {s : State U P σ} (past : (compose k L A).Reached d s) :
    A.Reached d s.body ∧ Sized s d := by
  induction past with
  | start y => exact ⟨.start y,start _⟩
  | after _ asked y ih =>
    obtain ⟨_,eq⟩ := original k L A asked
    rw [answered k L A _ eq]
    exact ⟨.after ih.1 eq _, ih.2.step _ _ _⟩

def price (q u v : Nat) := u + v + u + stepCost q + finishCost q + 8

theorem price_poly {q u v : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u)
    (pv : PolyBound v) : PolyBound (fun z ↦ price (q z) (u z) (v z)) :=
  ((((pu.add pv).add pu).add (step_poly pq)).add (finish_poly pq)).add (PolyBound.const 8)

theorem bounded (player : A.Within q u) (link : L.Within v) :
    (compose k L A).Within q (price q u v) where
  boot y := by
    have fee := player.boot y
    change (A.boot y).steps+5 ≤ _
    unfold price
    omega
  move i s past room := by
    obtain ⟨old,sized⟩ := reached k L A past
    have fee := player.move i _ old room
    cases eq : (A.move s.body).value with
    | inl b =>
      have last := finish_steps sized room k b
      simp only [compose,action,eq,price]
      omega
    | inr r =>
      have sent := link.send s.calls r
      simp only [compose,action,eq,price]
      omega
  resume i s r past room asked y := by
    obtain ⟨req,eq⟩ := original k L A asked
    obtain ⟨old,sized⟩ := reached k L A past
    have fee := player.move i _ old room.le
    have val := link.respond s.calls req y
    have body := player.resume i _ req old room eq (L.respond s.calls req y).value
    have next := step_steps sized room.le req y
      (A.resume s.body (L.respond s.calls req y).value).value
    simp only [compose,answer,eq,price]
    omega

end Proofs.BeeKEM.Security.Live.Phase.Meter
