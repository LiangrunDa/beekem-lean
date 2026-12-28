module

public import Proofs.BeeKEMVariants.D1.Vault.Script

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

structure Actor (B : ℕ) (P S W A : Type) where
  role : Fin B → Role
  init : A
  request : Fin B → A → Bool → Option (Fin B)
  live : Fin B → A → Bool
  consume : Fin B → A → Packet P W → Script B S W A
  accept : A → Bool

variable (M : Actor B P S W A) (t : ℕ) (I : Fin B → W)

def load (i : Fin B) (ok : Bool) (fresh : Option W) : Option (Bool → W) :=
  if ok then fresh.map fun J r ↦ if r ∧ t ≤ i.val then I i else J else none

def driver : Program B P S W (State B W A) where
  role := M.role
  init := ⟨M.init, fun _ ↦ .empty⟩
  request i a := M.request i a.app
  consume i a pkt x := (M.consume i a.app pkt).execute
    (put a.cells i (load t I i (M.live i a.app) x))

def target (q : Fin B) : Goal B (State B W A) where
  slot := q
  live a := M.live q a.app
  win a := M.accept a.app && flag a.cells q true

variable (π : Primitive P S W) (d : Lane B P S W)

def result := prefixAt π (driver M t I) d B

def verdict : ℝ := if M.accept (result M t I π d).value.app then 1 else 0

end BeeKEMVariants.Dynamic.Vault
