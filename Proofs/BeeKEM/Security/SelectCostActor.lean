module

public import Proofs.BeeKEM.Security.SelectCostTimely

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick)
open Cost.Exposed (AnswerTo)
open IdealSecret

structure Actor (U R σ : Type) where
  boot : R → Tick σ
  move : σ → Tick (Bool ⊕ Request U)
  resume : σ → R → Tick σ

namespace Actor

variable {U R σ : Type} {u : Nat} (C : Actor U R σ)

def final : Bool ⊕ Request U → Bool
  | .inl b => b
  | .inr _ => false

def compile : Nat → σ → Strategy U R
  | 0, s => .stop (final (C.move s).value)
  | d+1, s =>
    match (C.move s).value with
    | .inl b => .stop b
    | .inr r => .ask r (fun y ↦ compile d (C.resume s y).value)

def player (q : Nat) : Game.Player U R := fun y ↦ C.compile q (C.boot y).value

theorem compile_within (q : Nat) (s : σ) : (C.compile q s).Within q := by
  induction q generalizing s with
  | zero => trivial
  | succ q ih =>
    rw [compile]
    split
    · trivial
    · exact fun _ ↦ ih _

theorem queryBound (q : Nat) : Game.QueryBound (C.player q) q :=
  fun _ ↦ C.compile_within _ _

inductive Reached : Nat → σ → Prop
  | start (y : R) : Reached 0 (C.boot y).value
  | after {d : Nat} {s : σ} {req : Request U} (prior : Reached d s)
      (asked : (C.move s).value = .inr req) (y : R) :
      Reached (d+1) (C.resume s y).value

structure Within (q u : Nat) : Prop where
  boot : ∀ y, (C.boot y).steps ≤ u
  move : ∀ d s, C.Reached d s → d ≤ q → (C.move s).steps ≤ u
  resume : ∀ d s req, C.Reached d s → d < q → (C.move s).value = .inr req →
    ∀ y, (C.resume s y).steps ≤ u

theorem within_of_steps (q : Nat) (boot : ∀ y, (C.boot y).steps ≤ u)
    (move : ∀ s, (C.move s).steps ≤ u) (resume : ∀ s y, (C.resume s y).steps ≤ u) :
    C.Within q u :=
  ⟨boot, fun _ s _ _ ↦ move s, fun _ s _ _ _ _ ↦ resume s⟩

end Actor

structure Service (U : Type) (P : Suite) (n : Nat) where
  ready : Tick (U → P.PK)
  step : Nat → Public.State U P → Request U → Tick (Public.Frame U P)
  output : Public.Root U P → Tick (Bits n)

namespace Service

variable {U : Type} {P : Suite} {n u q : Nat} (V : Service U P n)

inductive Reached (k : Nat) : Nat → Public.State U P → Prop
  | start : Reached k 0 (none, ∅)
  | after {d : Nat} {s : Public.State U P} (prior : Reached k d s) (r : Request U) :
      Reached k (d+1) (V.step k s r).value.state

structure Within (q u : Nat) : Prop where
  ready : V.ready.steps ≤ u
  step : ∀ k d s, V.Reached k d s → d < q → ∀ r, (V.step k s r).steps ≤ u
  output : ∀ k d s, V.Reached k d s → d < q → ∀ r p,
    (V.step k s r).value.reply = .inr (some p) → (V.output p).steps ≤ u

def reply (t : Nat → Bits n) (w : Nat → Bool) (j : Nat) (r : Request U)
    (a : Public.Frame U P) : Tick (AnswerTo U P n) :=
  match a.reply with
  | .inl y => ⟨.inl y, 2⟩
  | .inr none => ⟨.inr none, 3⟩
  | .inr (some p) =>
    if r.cost = 1 ∧ w j = false then ⟨.inr (some (t j)), 8⟩
    else
      let y := V.output p
      ⟨.inr (some y.value), y.steps + 8⟩

theorem reply_steps (bound : V.Within q u) (t : Nat → Bits n) (w : Nat → Bool) (j k d : Nat)
    (s : Public.State U P) (seen : V.Reached k d s) (room : d < q) (r : Request U) :
    (V.reply t w j r (V.step k s r).value).steps ≤ u+8 := by
  rw [reply]
  split
  · change 2 ≤ u+8
    omega
  · change 3 ≤ u+8
    omega
  · rename_i p eq
    split
    · exact Nat.le_add_left 8 u
    · exact Nat.add_le_add_right (bound.output k d s seen room r p eq) 8

variable [DecidableEq U] (I : Public.Inputs U P) (out : Public.Root U P → Bits n)

structure Implements : Prop where
  ready : V.ready.value = I.initial
  step : ∀ k s r, (V.step k s r).value = I.plain k s r
  output : ∀ p, (V.output p).value = out p

variable {V I out}

theorem Implements.reply (ok : V.Implements I out) (t : Nat → Bits n) (w : Nat → Bool)
    (j : Nat) (r : Request U) (a : Public.Frame U P) :
    (V.reply t w j r a).value = Public.responseAt out t w j r a := by
  cases h : a.reply with
  | inl => simp [Service.reply, Public.responseAt, h]
  | inr addr =>
    cases addr with
    | none => simp [Service.reply, Public.responseAt, h]
    | some p =>
      cases r <;> cases b : w j <;>
        simp [Service.reply, Public.responseAt, h, Request.cost, b, ok.output]

theorem Implements.size (ok : V.Implements I out) {k d : Nat} {s : Public.State U P}
    (seen : V.Reached k d s) : Cost.Exposed.size s.1 ≤ d := by
  induction seen with
  | start => exact le_rfl
  | after _ r ih =>
    rw [ok.step]
    exact (Cost.Exposed.plain_size I k _ r).trans (Nat.succ_le_succ ih)

end Service
end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
