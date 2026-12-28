module

public import Proofs.BeeKEM.Security.OracleAtomicGame
public import Proofs.BeeKEM.Security.PhaseCostLearningFair

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

structure Program (A : Type) where
  width : Nat
  read : Bits width → Tick (Option A)

variable {A B X : Type}

def Program.run (p : Program A) (f : A → X → Bool) (x : Bits p.width × X) : Bool :=
  match (p.read x.1).value with
  | some a => f a x.2
  | none => false

def compile (G : Generator X) (F : X → A) : Program A where
  width := Nat.clog 2 G.width
  read t :=
    let index := encode t
    if h : index.value.val < G.width then
      let s := G.read ⟨index.value.val,h⟩
      ⟨some (F s.value),index.steps+s.steps+6⟩
    else ⟨none,index.steps+3⟩

theorem value (G : Generator X) (F : X → A) (t : Bits (Nat.clog 2 G.width)) :
    ((compile G F).read t).value =
      if h : (rank _ t).val < G.width then some (F (G.get ⟨_,h⟩)) else none := by
  simp only [compile,encode_value]
  split <;> rfl

def Program.Within (p : Program A) (price : A → Nat → Prop) (b : Nat) : Prop :=
  p.width ≤ b ∧ ∀ t, ∃ r, (p.read t).steps + r ≤ b ∧
    ∀ a, (p.read t).value = some a → price a r

theorem within (G : Generator X) (F : X → A)
    (price : A → Nat → Prop) {p r : Nat}
    (cheap : ∀ i, (G.read i).steps ≤ p) (test : ∀ x, price (F x) r) :
    (compile G F).Within price (8 * Nat.clog 2 G.width + p + 8 + r) := by
  constructor
  · change Nat.clog 2 G.width ≤ _
    omega
  intro t
  refine ⟨r,Nat.add_le_add_right ?_ _,?_⟩
  · dsimp only [compile] at t ⊢
    split
    · rename_i ok
      have le := cheap ⟨_,ok⟩
      simp only [encode_steps]
      omega
    · simp only [encode_steps]
      omega
  · intro a h
    rw [value G F t] at h
    split at h
    · cases h
      exact test _
    · contradiction

abbrev Programs (A : Nat → Type) := ∀ z, Nat → Program (A z)

variable {A X : Nat → Type}

def Fast (price : ∀ z, A z → Nat → Prop) (a : Programs A) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → (a z k).Within (price z) (b z)

def programs (G : ∀ z, Generator (X z)) (F : ∀ z, Nat → X z → A z) : Programs A :=
  fun z k ↦ compile (G z) (F z k)

theorem fast {G : ∀ z, Generator (X z)} {F : ∀ z, Nat → X z → A z}
    (price : ∀ z, A z → Nat → Prop) (gen : Generator.Fast G) {r : Nat → Nat}
    (pr : PolyBound r) (test : ∀ z k, 1 ≤ k → ∀ x, price z (F z k x) (r z)) :
    Fast price (programs G F) := by
  obtain ⟨p,pp,cheap⟩ := gen.cost
  have cap := (((PolyBound.const 8).mul gen.short).add pp).add (PolyBound.const 8)
  exact ⟨_,cap.add pr,fun z k pos ↦ within _ _ _ (cheap z) (test z k pos)⟩

end Proofs.BeeKEM.Security.Oracle.RandomBits
