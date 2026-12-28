module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedArrival

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

abbrev Slots (M : Nat) := Fin M → Nat → Nat
abbrev Network (M : Nat) := Fin M → Site M

inductive Input (M : Nat) where
  | quiet
  | publish (e : Variants.C1.Event (Fin M)) (slot : Nat)
  | deliver (x : Fin M) (as : List (Item M))

variable {φ : Slots M} {w : Network M} {msg : Input M}

def step (w : Network M) : Input M → Network M
  | .quiet => w
  | .publish e slot =>
    let z := w e.author
    Function.update w e.author (z.single e.author (z.make e slot))
  | .deliver x as => Function.update w x ((w x).accept x as)

def charge (w : Network M) : Input M → Nat
  | .quiet => 0
  | .publish e slot => singleFrames (w e.author) ((w e.author).make e slot)
  | .deliver x as => acceptFrames (w x) x as

def upper (g : Variants.C1.History (Fin M)) : Ledger.Decision (Fin M) → Nat
  | .publish e => 104 * RosterTree.levels (people g e.author) + 813
  | .receive x i => receiveBound g x i
  | _ => 0

def Supplied (g : Variants.C1.History (Fin M)) (φ : Slots M) (msg : Input M) :
    Ledger.Decision (Fin M) → Prop
  | .publish e => msg = .publish e (φ e.author g.rank)
  | .receive x i => ∃ as, msg = .deliver x as ∧ Supply g x i (φ x) as
  | _ => msg = .quiet

def Correct (w : Network M) (g : Variants.C1.History (Fin M)) (φ : Slots M) :=
  ∀ x, Good (w x) g (g.inbox x) x (φ x)

structure Advance (w : Network M) (φ : Slots M) (msg : Input M)
    (h : Variants.C1.History (Fin M)) (bound : Nat) : Prop where
  good : Correct (step w msg) h φ
  peak : ∀ x, (step w msg x).capacity = max (w x).capacity (people h x)
  cost : charge w msg ≤ bound

theorem unchanged (valid : Correct w g φ) : Advance w φ .quiet g 0 :=
  ⟨valid,fun x ↦ (max_eq_left (valid x).le_capacity).symm,le_rfl⟩

theorem Correct.issue (valid : Correct w g φ) (e : Variants.C1.Event (Fin M)) :
    Advance w φ (.publish e (φ e.author g.rank)) (g.publish e) (upper g (.publish e)) := by
  have new := (valid e.author).issue (e := e)
  have all : Correct (step w (.publish e (φ e.author g.rank))) (g.publish e) φ := by
    intro y
    by_cases same : y = e.author
    · rw [same,step,Function.update_self]
      exact new.1
    rw [step,Function.update_of_ne same,History.publish_other _ _ same]
    exact (valid y).stable (g.publish_extends e) (g.sub y)
  refine ⟨all,?_,((valid e.author).issue_charge (e := e)).2⟩
  intro y
  by_cases same : y = e.author
  · rw [same,step,Function.update_self]
    exact new.2
  have le := (all y).le_capacity
  rw [step,Function.update_of_ne same] at le ⊢
  exact (max_eq_left le).symm

theorem Correct.arrive (valid : Correct w g φ) (known : i ∈ g.seen)
    (fresh : i ∉ g.inbox x) {as : List (Item M)} (src : Supply g x i (φ x) as) :
    Advance w φ (.deliver x as) (g.receive x i) (upper g (.receive x i)) := by
  have new := (valid x).accept known fresh src
  have all : Correct (step w (.deliver x as)) (g.receive x i) φ := by
    intro y
    by_cases same : y = x
    · rw [same,step,Function.update_self]
      exact new.1
    rw [step,Function.update_of_ne same,History.receive_other _ _ _ same]
    exact (valid y).stable (g.receive_extends x i) (g.sub y)
  refine ⟨all,?_,new.2.2⟩
  intro y
  by_cases same : y = x
  · rw [same,step,Function.update_self]
    exact new.2.1
  have le := (all y).le_capacity
  rw [step,Function.update_of_ne same] at le ⊢
  exact (max_eq_left le).symm

theorem Correct.request {st : Ledger.State (Fin M)} {r : Request (Fin M)}
    (valid : Correct w st.hist φ) (src : Supplied st.hist φ msg (Ledger.plan st r)) :
    Advance w φ msg (Ledger.step st r).hist (upper st.hist (Ledger.plan st r)) := by
  rw [Head.Trace.history]
  cases dec : Ledger.plan st r with
  | publish e =>
    rw [dec,Supplied] at src
    rw [src]
    exact valid.issue e
  | receive x i =>
    rw [dec,Supplied] at src
    obtain ⟨as,rfl,out⟩ := src
    obtain ⟨_,_,known,fresh,_⟩ := Ledger.receive_origin dec
    exact valid.arrive known fresh out
  | _ =>
    rw [dec] at src
    change msg = .quiet at src
    rw [src]
    exact unchanged valid

end BeeKEMVariants.Dynamic.Maintained
