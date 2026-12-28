module

public import Proofs.BeeKEMVariants.D1.Wire.PagedShape

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {M p i j k x y z : ℕ} {d : Finset ℕ}

def slot (M p o : ℕ) :=
  if o = 0 then 0
  else if o = M then 1
  else
    let i := M-o
    if i ≤ p then i+2 else p+3+i.log2

def width (p : ℕ) := 2*p+3

def Key (M : ℕ) (d : Finset ℕ) (o : ℕ) :=
  o = 0 ∨ o = M ∨ (o < M ∧ M-o ∈ d)

def Two (S : ℕ → Prop) :=
  ∀ ⦃i j k⦄, S i → S j → S k → i = j ∨ i = k ∨ j = k

theorem bounded (shape : Shape d) (count : d.card ≤ p) (ok : Key M d x) :
    slot M p x < width p := by
  rw [slot,width]
  split
  · omega
  split
  · omega
  dsimp only
  split
  · omega
  rcases ok with rfl|rfl|⟨_,a⟩
  · contradiction
  · contradiction
  have := shape.depth a
  omega

theorem high (a : Key M d x) (b : Key M d y) (collide : slot M p x = slot M p y) (ne : x ≠ y) :
    x < M ∧ M-x ∈ d ∧ y < M ∧ M-y ∈ d ∧ p < M-x ∧ (M-x).log2 = (M-y).log2 := by
  have ax : x ≤ M := by rcases a with rfl|rfl|⟨lx,_⟩ <;> omega
  have ay : y ≤ M := by rcases b with rfl|rfl|⟨ly,_⟩ <;> omega
  dsimp only [slot] at collide
  split_ifs at collide <;> try omega
  obtain ⟨lx,hx⟩ := (a.resolve_left (by assumption)).resolve_left (by assumption)
  obtain ⟨ly,hy⟩ := (b.resolve_left (by assumption)).resolve_left (by assumption)
  exact ⟨lx,hx,ly,hy,by omega,by omega⟩

theorem two (shape : Shape d) (count : d.card ≤ p) (i : ℕ) :
    Two (fun x ↦ Key M d x ∧ slot M p x = i) := by
  rintro x y z ⟨u,h⟩ ⟨v,g⟩ ⟨w,f⟩
  by_cases xy : x=y
  · exact .inl xy
  by_cases xz : x=z
  · exact .inr (.inl xz)
  obtain ⟨lx,a,ly,b,gt,b₁⟩ := high u v (h.trans g.symm) xy
  obtain ⟨_,_,lz,c,_,b₂⟩ := high u w (h.trans f.symm) xz
  have := shape.two a b c (count.trans_lt gt) b₁ b₂
  omega

end BeeKEMVariants.Dynamic.D1Wire.Paged
