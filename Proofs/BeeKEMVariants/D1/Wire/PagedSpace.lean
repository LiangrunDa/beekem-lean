module

public import Proofs.BeeKEMVariants.D1.Wire.PagedGlobal

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

abbrev Address := Sum (ℕ × Fin 2) (ℕ × Fin 5)

def address : Address → ℕ
  | .inl (i,k) => 7*i+k.val
  | .inr (j,k) => 7*j+2+k.val

theorem address_injective : Function.Injective address := by
  rintro (⟨i,k⟩ | ⟨i,k⟩) (⟨j,l⟩ | ⟨j,l⟩) eq <;>
    simp only [address] at eq <;> simp <;> omega

variable {α : Type} {r : RAM α} {H P : ℕ}

def touched (r : RAM α) := 2*r.heads+5*r.used+r.heads+2

def provision (r : RAM α) := 7*(max r.heads r.used)+r.heads+2

def allocated (r : RAM α) : Address → Prop
  | .inl (i,_) => i < r.heads
  | .inr (j,_) => j < r.used

structure Space (r : RAM α) (H P : ℕ) : Prop where
  bound : ∀ a, allocated r a → address a < 14*P+21*H
  cells : touched r = 10*P+18*H+2
  reserve : provision r = 14*P+22*H+2
  bits : ∀ w : ℕ, w*touched r ≤ w*(14*P+22*H+2)

theorem space (heads : r.heads = H) (bins : r.used = 2*P+3*H) : Space r H P := by
  constructor
  · rintro (⟨i,k⟩ | ⟨j,k⟩) h <;> simp only [allocated] at h <;> simp only [address] <;> omega
  · unfold touched; omega
  · unfold provision; omega
  · intro w
    apply Nat.mul_le_mul_left
    unfold touched
    omega

open Proofs.BeeKEM.Variants.C1.Head

theorem Gate.Checked.space {M : ℕ} {world : Finset ℕ}
    {name : ℕ → LocalName.Name (Fin M)} {m : ℕ → Patch Word Word}
    {is : List ℕ} {x : Fin M} {vs : List (Gate.File M)} {r : Gate.Intake M}
    (ok : Gate.Checked world name m is x vs r) :
    Space r.state.ram is.toFinset.card (volume ((first is).map m)) :=
  Paged.space ok.pages ok.bins

end BeeKEMVariants.Dynamic.D1Wire.Paged
