module

public import Proofs.BeeKEMVariants.D1.Controller.Fields

/-! After fixing all controller and player coins, accesses to personal
keys can be recorded as an arbitrary adaptive decision tree. -/

@[expose] public section

namespace BeeKEMVariants.Dynamic.Controller
open Replay

inductive Probe (B : ℕ) (S A : Type) where
  | done (a : A)
  | expose (b : Fin B) (next : S → Probe B S A)

variable {B : ℕ} {P S W A : Type}

structure Result (B : ℕ) (A : Type) where
  value : A
  exposed : Finset (Fin B)

def Probe.run (keys : Fin B → S) : Probe B S A → Result B A
  | .done a => ⟨a,∅⟩
  | .expose q next =>
    let z := run keys (next (keys q))
    ⟨z.value,insert q z.exposed⟩

theorem Probe.replay {u v : Fin B → S} (t : Probe B S A)
    (same : ∀ q ∈ (t.run u).exposed, u q = v q) : t.run u = t.run v := by
  induction t with
  | done => rfl
  | expose q n ih =>
    have head := same q (Finset.mem_insert_self ..)
    have tail := ih (u q) (fun b h ↦ same b (Finset.mem_insert_of_mem h))
    simp only [run,← head,tail]

structure Program (B : ℕ) (P S W A : Type) where
  role : Fin B → Role
  init : A
  request : Fin B → A → Bool → Option (Fin B)
  consume : Fin B → A → Packet P W → Option W → Probe B (Option S) A

variable (π : Primitive P S W) (L : Program B P S W A)
    (d : Lane B P S W)

def Program.edge (L : Program B P S W A) (j : Fin B) (a : A) (r : Bool) :=
  pointer L.role j r (L.request j a r)

def available (j i : Fin B) : Option S :=
  if i ≤ j ∧ L.role i = .member then some (d i).1.pair.2 else none

def consumeAt (j : Fin B) (a : A) : Result B A :=
  let pkt := emit π (L.role j) (L.edge j a) j d
  let secret := if L.role j = .session then some (d j).1.word else none
  (L.consume j a pkt secret).run (available L d j)

def prefixAt : ℕ → Result B A
  | 0 => ⟨L.init,∅⟩
  | n+1 =>
    let prev := prefixAt n
    if h : n < B then
      let now := consumeAt π L d ⟨n,h⟩ prev.value
      ⟨now.value,prev.exposed ∪ now.exposed⟩
    else prev

end BeeKEMVariants.Dynamic.Controller
