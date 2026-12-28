module

public import Proofs.BeeKEM.Security.CommonPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

structure Search (X : Type) (P : Suite) (n m q h L B : Nat) where
  group : Slot q → Bool → Fin L → Fin B
  code : Fin L → X → Bool
  gather : Slot q → Bool → Fin B → (X → Bool) → Option (Fin L)
  start : Slot q → Bool → Fin B → Input P n m q h → X → Bool
  next : Slot q → Bool → Fin B → Input P n m q h → (X → Bool) → X → Bool
  steps : Nat

namespace Search

variable {X : Type} {P : Suite} {n m q h L B : Nat}

abbrev Order (X : Type) (P : Suite) (n m q h B : Nat) :=
  Slot q → Bool → Fin B → Input P n m q h → X → Nat

variable (R : Search X P n m q h L B) (F : Test P n m q h L)
    (order : Order X P n m q h B)

def guess (j : Slot q) (b : Bool) (i : Fin B) (v : Input P n m q h) : Nat → X → Bool
  | 0 => R.start j b i v
  | t+1 => R.next j b i v (guess j b i v t)

def decoder : Decoder P n m q h L B where
  group := R.group
  solve j b i v := R.gather j b i (R.guess j b i v R.steps)

def Correct : Prop :=
  ∀ j b r, R.gather j b (R.group j b r) (R.code r) = some r

def Progress : Prop :=
  ∀ j b r v, F j b r v = true → ∀ x,
    let i := R.group j b r
    order j b i v x < R.steps ∧ ∀ a : X → Bool,
      (∀ y, order j b i v y < order j b i v x → a y = R.code r y) →
        R.next j b i v a x = R.code r x

theorem settled (step : R.Progress F order) (j : Slot q) (b : Bool) (r : Fin L)
    (v : Input P n m q h) (ok : F j b r v = true) (t : Nat) :
    ∀ x, order j b (R.group j b r) v x < t →
      R.guess j b (R.group j b r) v t x = R.code r x := by
  induction t with
  | zero => exact fun _ lt ↦ (Nat.not_lt_zero _ lt).elim
  | succ t ih =>
    intro x lt
    rw [guess]
    exact (step j b r v ok x).2 _ fun y hy ↦ ih y (hy.trans_le (Nat.le_of_lt_succ lt))

theorem recover (step : R.Progress F order) (j : Slot q) (b : Bool) (r : Fin L)
    (v : Input P n m q h) (ok : F j b r v = true) :
    R.guess j b (R.group j b r) v R.steps = R.code r :=
  funext fun x ↦ R.settled F order step j b r v ok _ _ (step j b r v ok x).1

theorem complete (read : R.Correct) (step : R.Progress F order) : Complete R.decoder F := by
  intro j b r v yes
  change R.gather j b (R.group j b r) (R.guess j b (R.group j b r) v R.steps) = some r
  rw [R.recover F order step j b r v yes,read j b r]

theorem progress_of_fixed
    (fixed : ∀ j b r v, F j b r v = true →
      R.next j b (R.group j b r) v (R.code r) = R.code r)
    (bound : ∀ j b r v, F j b r v = true → ∀ x, order j b (R.group j b r) v x < R.steps)
    (uses : ∀ j b r v, F j b r v = true → ∀ x (a c : X → Bool),
      let i := R.group j b r
      (∀ y, order j b i v y < order j b i v x → a y = c y) →
        R.next j b i v a x = R.next j b i v c x) : R.Progress F order := by
  intro j b r v yes x
  exact ⟨bound j b r v yes x,fun a ok ↦
    (uses j b r v yes x a (R.code r) ok).trans (congrFun (fixed j b r v yes) x)⟩

theorem complete_of_fixed
    (read : R.Correct)
    (fixed : ∀ j b r v, F j b r v = true →
      R.next j b (R.group j b r) v (R.code r) = R.code r)
    (bound : ∀ j b r v, F j b r v = true → ∀ x, order j b (R.group j b r) v x < R.steps)
    (uses : ∀ j b r v, F j b r v = true → ∀ x (a c : X → Bool),
      let i := R.group j b r
      (∀ y, order j b i v y < order j b i v x → a y = c y) →
        R.next j b i v a x = R.next j b i v c x) : Complete R.decoder F :=
  R.complete F order read (R.progress_of_fixed F order fixed bound uses)

end Search
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
