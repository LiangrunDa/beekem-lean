module

public import Proofs.BeeKEMVariants.D1.Controller.Gate

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

/-- false is a reveal, true a challenge. Both use the same one-shot slot.
Only the experimental controller stores the two possible oracle replies. -/
inductive Cell (W : Type) where
  | empty
  | fresh (answer : Bool → W)
  | spent (how : Bool)

abbrev Store (B : ℕ) (W : Type) := Fin B → Cell W

def put (v : Store B W) (i : Fin B) (f : Option (Bool → W)) : Store B W :=
  match v i, f with
  | .empty, some a => Function.update v i (.fresh a)
  | _, _ => v

def take (v : Store B W) (i : Fin B) (r : Bool) : Option W × Store B W :=
  match v i with
  | .fresh f => (some (f r),Function.update v i (.spent r))
  | _ => (none,v)

def used (v : Store B W) (q : Fin B) (s : Bool) : Prop := v q = .spent s

def flag (v : Store B W) (q : Fin B) (s : Bool) : Bool :=
  match v q with
  | .spent r => decide (r = s)
  | _ => false

theorem flag_iff (v : Store B W) (q : Fin B) (s : Bool) :
    flag v q s ↔ used v q s := by
  unfold flag used
  cases v q <;> simp

variable {v u : Store B W} {q i : Fin B} {s r : Bool}

theorem used.put (yes : used v q s) (i : Fin B) (a : Option (Bool → W)) :
    used (Vault.put v i a) q s := by
  unfold Vault.put
  by_cases h : q = i
  · subst i
    unfold used at *
    simp [yes]
  split <;> first | exact yes | simpa [used,h] using yes

theorem used.take (yes : used v q s) (i : Fin B) (r : Bool) :
    used (Vault.take v i r).2 q s := by
  unfold Vault.take
  by_cases h : q = i
  · subst i
    unfold used at *
    simp [yes]
  split <;> first | exact yes | simpa [used,h] using yes

def Matches (q : Fin B) (s : Bool) (i : Fin B) : Cell W → Cell W → Prop
  | .empty, .empty => True
  | .fresh f, .fresh g => ∀ r, (i ≠ q ∨ r ≠ s) → f r = g r
  | .spent r, .spent t => r = t
  | _, _ => False

def Coupled (q : Fin B) (s : Bool) (v u : Store B W) : Prop :=
  ∀ i, Matches q s i (v i) (u i)

def Compatible (q : Fin B) (s : Bool) (i : Fin B) :
    Option (Bool → W) → Option (Bool → W) → Prop
  | none,none => True
  | some f,some g => ∀ r, (i ≠ q ∨ r ≠ s) → f r = g r
  | _,_ => False

theorem Coupled.flag (p : Coupled q s v u) (i : Fin B) (r : Bool) :
    Vault.flag v i r = Vault.flag u i r := by
  have h := p i
  unfold Vault.flag
  cases hv : v i <;> cases hu : u i <;> simp_all [Matches]

theorem Coupled.put (p : Coupled q s v u) {a b : Option (Bool → W)}
    (h : Compatible q s i a b) :
    Coupled q s (Vault.put v i a) (Vault.put u i b) := by
  intro j
  have hj := p j
  have hi := p i
  by_cases eq : j = i
  · subst j
    unfold Vault.put
    cases hv : v i <;> cases hu : u i <;> cases a <;> cases b <;>
      simp_all [Matches,Compatible]
  have other (w : Store B W) (k : Option (Bool → W)) : Vault.put w i k j = w j := by
    unfold Vault.put
    cases w i <;> cases k <;> simp [eq]
  rw [other,other]
  exact hj

theorem Coupled.take (p : Coupled q s v u) (i : Fin B) (r : Bool) :
    (used (Vault.take v i r).2 q s ∧ used (Vault.take u i r).2 q s) ∨
    ((Vault.take v i r).1 = (Vault.take u i r).1 ∧
     Coupled q s (Vault.take v i r).2 (Vault.take u i r).2) := by
  have h := p i
  have both : Coupled q s (Function.update v i (.spent r)) (Function.update u i (.spent r)) := by
    intro j
    by_cases e : j = i
    · subst j
      simp [Matches]
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact p j
  cases hv : v i <;> cases hu : u i <;> rw [hv,hu] at h <;>
    try first | contradiction | (right; simp [Vault.take,hv,hu,p]; done)
  by_cases bad : i = q ∧ r = s
  · obtain ⟨rfl,rfl⟩ := bad
    exact Or.inl (by simp [Vault.take,hv,hu,used])
  have ne : i ≠ q ∨ r ≠ s := by tauto
  have ans := h r ne
  exact Or.inr (by simp [Vault.take,hv,hu,ans,both])

end BeeKEMVariants.Dynamic.Vault
