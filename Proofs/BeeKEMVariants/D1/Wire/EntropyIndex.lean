module

public import Proofs.BeeKEMVariants.D1.Wire.Wire

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Entropy

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

abbrev Block (M n b : ℕ) := Fin (M+1) → Embedding.Bucket (Bits n) (Bits b)
abbrev Coord (M : ℕ) := Fin (M+1) × Option Bool
abbrev SeedIx (d : Finset ℕ) (live : Bool) :=
  Fin live.toNat ⊕ (↥d × Option Bool) ⊕ Fin live.toNat
abbrev Sparse (d : Finset ℕ) (live : Bool) (n b : ℕ) :=
  (SeedIx d live → Bits n) × (Fin live.toNat → Bits b)

variable {Q M n b z : ℕ} {q q' : Fin Q} {d : Finset ℕ} {live : Bool}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits}

def block (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) :
    Block M (S.pairs z).length (bits z) := fun i ↦ X (Birth.slot q i)

def offset (M i : ℕ) : Fin (M+1) := ⟨M-i,by omega⟩

def seedAt (M : ℕ) : SeedIx d live → Coord M
  | .inl _ => (0,none)
  | .inr (.inl (i,r)) => (offset M i,r)
  | .inr (.inr _) => (Fin.last M,some false)

def wordAt (M : ℕ) (_ : Fin live.toNat) : Coord M := (Fin.last M,none)

def seed (x : Block M n b) (p : Coord M) : Bits n :=
  match p.2 with
  | none => (x p.1).1
  | some r => ((x p.1).2.2 r).1

def word (x : Block M n b) (p : Coord M) : Bits b :=
  match p.2 with
  | none => (x p.1).2.1
  | some r => ((x p.1).2.2 r).2

def project (d : Finset ℕ) (live : Bool) (x : Block M n b) : Sparse d live n b :=
  (fun i ↦ seed x (seedAt M i),fun i ↦ word x (wordAt M i))

theorem seed_count (d : Finset ℕ) (live : Bool) :
    Fintype.card (SeedIx d live) = 3*d.card + 2*live.toNat := by
  simp only [SeedIx,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_coe,Fintype.card_option,Fintype.card_bool]
  omega

theorem sparse_count (d : Finset ℕ) (live : Bool) (n b : ℕ) :
    Fintype.card (Sparse d live n b) = 2^((3*d.card + 2*live.toNat)*n + live.toNat*b) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,seed_count]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
  rw [pow_add, Nat.mul_comm n, Nat.mul_comm b]

private theorem one (x y : Fin live.toNat) : x = y := by
  have le : live.toNat ≤ 1 := by cases live <;> decide
  exact Fin.ext (by omega)

theorem seedAt_injective (shape : ∀ i ∈ d, 0 < i ∧ i < M) :
    Function.Injective (seedAt (d := d) (live := live) M) := by
  rintro (x | (⟨i,s⟩ | x)) (y | (⟨j,r⟩ | y)) eq
  · exact congrArg _ (one x y)
  · have := shape _ j.property
    have h : 0 = M-j.val := congrArg (fun p : Coord M ↦ p.1.val) eq
    omega
  · have h : (none : Option Bool) = some false := congrArg Prod.snd eq
    contradiction
  · have := shape _ i.property
    have h : M-i.val = 0 := congrArg (fun p : Coord M ↦ p.1.val) eq
    omega
  · have := shape _ i.property
    have := shape _ j.property
    have h : M-i.val = M-j.val := congrArg (fun p : Coord M ↦ p.1.val) eq
    have same : i = j := Subtype.ext (by omega)
    have dir : s = r := congrArg Prod.snd eq
    rw [same,dir]
  · have := shape _ i.property
    have h : M-i.val = M := congrArg (fun p : Coord M ↦ p.1.val) eq
    omega
  · have h : some false = (none : Option Bool) := congrArg Prod.snd eq
    contradiction
  · have := shape _ j.property
    have h : M = M-j.val := congrArg (fun p : Coord M ↦ p.1.val) eq
    omega
  · rw [one x y]

theorem wordAt_injective (M : ℕ) :
    Function.Injective (wordAt (live := live) M) := fun x y _ ↦ one x y

def selected (M : ℕ) : SeedIx d live ⊕ Fin live.toNat → Coord M ⊕ Coord M :=
  Sum.map (seedAt M) (wordAt M)

theorem selected_injective (shape : ∀ i ∈ d, 0 < i ∧ i < M) :
    Function.Injective (selected (d := d) (live := live) M) := by
  rintro (s | w) (s' | w') h
  · exact congrArg Sum.inl (seedAt_injective shape (Sum.inl.inj h))
  · cases h
  · cases h
  exact congrArg Sum.inr (one w w')

theorem disjoint_blocks (ne : q ≠ q') (i j : Fin (M+1)) :
    Birth.slot q i ≠ Birth.slot q' j := fun eq ↦ ne (Birth.slot_inj.mp eq).1

def dirty (h : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M)) :=
  (Recover.layout (h.publish a) h.rank).dirty

end BeeKEMVariants.Dynamic.D1Wire.Entropy
