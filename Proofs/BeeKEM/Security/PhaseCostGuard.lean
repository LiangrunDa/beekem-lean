module

public import Proofs.BeeKEM.Security.SelectCostActor
public import Proofs.BeeKEM.Security.Observable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

structure Rule (U R : Type) where
  ready : R → Tick Bool
  accepts : Request U → R → Tick Bool

variable {U R σ : Type} {p u q d : Nat} (G : Rule U R) (A : Actor U R σ)

namespace Rule

structure Price (u : Nat) : Prop where
  ready : ∀ y, (G.ready y).steps ≤ u
  accepts : ∀ r y, (G.accepts r y).steps ≤ u

inductive Reached : Nat → σ → Prop
  | start (y : R) (ok : (G.ready y).value = true) : Reached 0 (A.boot y).value
  | after {d : Nat} {s : σ} {r : Request U} (old : Reached d s)
      (asked : (A.move s).value = .inr r) (y : R) (ok : (G.accepts r y).value = true) :
      Reached (d+1) (A.resume s y).value

structure Within (q p : Nat) : Prop where
  boot : ∀ y, (G.ready y).value = true → (A.boot y).steps ≤ p
  move : ∀ d s, G.Reached A d s → d ≤ q → (A.move s).steps ≤ p
  resume : ∀ d s r, G.Reached A d s → d < q → (A.move s).value = .inr r →
    ∀ y, (G.accepts r y).value = true → (A.resume s y).steps ≤ p

theorem Reached.raw {s : σ} (h : G.Reached A d s) : A.Reached d s := by
  induction h with
  | start y _ => exact .start y
  | after _ asked y _ ih => exact .after ih asked y

theorem of_full (ok : A.Within q p) : G.Within A q p :=
  ⟨fun y _ ↦ ok.boot y,
    fun j s a room ↦ ok.move j s (a.raw G A) room,
    fun j s r a room ask y _ ↦ ok.resume j s r (a.raw G A) room ask y⟩

def start (y : R) : Tick (Option σ) :=
  let h := G.ready y
  if h.value then
    let v := A.boot y
    ⟨some v.value,h.steps+v.steps+3⟩
  else ⟨none,h.steps+2⟩

def move (A : Actor U R σ) : Option σ → Tick (Bool ⊕ Request U)
  | none => ⟨.inl false,1⟩
  | some s =>
    let v := A.move s
    ⟨v.value,v.steps+2⟩

def continueAt (s : σ) (y : R) : Tick (Option σ) :=
  let a := A.move s
  match a.value with
  | .inl _ => ⟨none,a.steps+2⟩
  | .inr r =>
    let h := G.accepts r y
    if h.value then
      let v := A.resume s y
      ⟨some v.value,a.steps+h.steps+v.steps+6⟩
    else ⟨none,a.steps+h.steps+4⟩

def actor : Actor U R (Option σ) where
  boot := G.start A
  move := move A
  resume s y := match s with
    | none => ⟨none,1⟩
    | some a => G.continueAt A a y

theorem reached {s : Option σ} (seen : (G.actor A).Reached d s) :
    ∀ a, s = some a → G.Reached A d a := by
  induction seen with
  | start y =>
    simp only [actor,start]
    split
    · rename_i ok
      intro a eq
      cases eq
      exact .start y ok
    · intro a eq
      contradiction
  | @after d s r old asked y ih =>
    cases s with
    | none => contradiction
    | some a =>
      change (A.move a).value = .inr r at asked
      simp only [actor,continueAt,asked]
      split
      · rename_i ok
        intro x eq
        cases eq
        exact .after (ih a rfl) asked y ok
      · intro x eq
        contradiction

def cost (p u : Nat) := p+u+p+6

theorem bounded (cheap : G.Within A q p) (test : G.Price u) :
    (G.actor A).Within q (cost p u) where
  boot y := by
    have rate := test.ready y
    simp only [actor,start,cost]
    split
    · rename_i ok
      have charge := cheap.boot y ok
      dsimp only
      omega
    · dsimp only
      omega
  move j s path room := by
    cases s with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some a =>
      have fee := cheap.move j a (G.reached A path a rfl) room
      change (A.move a).steps + 2 ≤ cost p u
      unfold cost
      omega
  resume j s r path room ask y := by
    cases s with
    | none => contradiction
    | some a =>
      change (A.move a).value = .inr r at ask
      have past := G.reached A path a rfl
      have charge := cheap.move j a past room.le
      have read := test.accepts r y
      simp only [actor,continueAt,ask,cost]
      split
      · rename_i ok
        have fee := cheap.resume j a r past room ask y ok
        dsimp only
        omega
      · dsimp only
        omega

theorem cost_poly {p u : Nat → Nat} (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (p z) (u z)) :=
  ((pp.add pu).add pp).add (PolyBound.const 6)

end Rule

end Proofs.BeeKEM.Security.Live.Phase.Guard
