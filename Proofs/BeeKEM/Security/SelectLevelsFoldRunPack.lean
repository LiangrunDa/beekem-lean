module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRunAtom

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook

open Online.Adaptive.Ordinal (index index_eq Chart)

variable {W B : Finset Nat} {r d l k R : Nat}

variable {V D : User m → Finset Nat} {b : User m}

def keys (V D : User m → Finset Nat) : Finset (User m × Nat) :=
  univ.biUnion fun b ↦ (jobs (V b) (D b)).image (Prod.mk b)

theorem mem_keys : (b,l) ∈ keys V D ↔ l ∈ jobs (V b) (D b) := by
  simp [keys]

def cost (V D : User m → Finset Nat) := (keys V D).card

abbrev Word (m q R : Nat) := Fin R → Atom m q

def denies (C : Word m q R) (b : User m) (r : Nat) : Prop :=
  ∃ j, (C j).1 = b ∧ Atom.blocks (C j) r

def Separates (C : Word m q R) (V D : User m → Finset Nat) : Prop :=
  (∀ b, ∀ r ∈ V b, ¬denies C b r) ∧ ∀ b, ∀ r ∈ D b, denies C b r

theorem pack {α β : Type} (s : Finset α) (g : α → β) (blank : β) (le : s.card ≤ R) :
    ∃ f : Fin R → β, (∀ j, f j = blank ∨ ∃ x ∈ s, f j = g x) ∧
      ∀ x ∈ s, ∃ j, f j = g x := by
  let e := s.equivFin
  let f := fun j : Fin R ↦ if h : j.val < s.card then g (e.symm ⟨j.val,h⟩).val else blank
  refine ⟨f,?_,?_⟩
  · intro j
    dsimp [f]
    split
    · exact .inr ⟨_,Subtype.property _,rfl⟩
    exact .inl rfl
  intro x hx
  let j := e ⟨x,hx⟩
  refine ⟨Fin.castLE le j,?_⟩
  change (if h : j.val < s.card then g (e.symm ⟨j.val,h⟩).val else blank) = g x
  simp [j]

theorem build (bound : ∀ b, roof (V b) ≤ q+1) (ok : ∀ b, Disjoint (V b) (D b))
    (le : cost V D ≤ R) : ∃ C : Word m q R, Separates C V D := by
  let g := fun p : User m × Nat ↦ record q p.1 (V p.1) (D p.1) p.2
  obtain ⟨C,listed,each⟩ := pack (keys V D) g (Atom.blank m q) le
  refine ⟨C,?_,?_⟩
  · rintro b r mem ⟨j,addr,bad⟩
    rcases listed j with eq|⟨⟨x,l⟩,key,eq⟩
    · rw [eq] at bad
      exact Atom.clear ((below mem).trans (bound b)) bad
    rw [eq] at addr bad
    change x = b at addr
    subst x
    exact record_free (bound b) (mem_keys.mp key) (ok b) mem bad
  intro b r mem
  obtain ⟨l,job,hit⟩ := record_hit (b := b) (bound b) (ok b) mem
  obtain ⟨j,eq⟩ := each (b,l) (mem_keys.mpr job)
  exact ⟨j,by rw [eq]; rfl,by rw [eq]; exact hit⟩

end RunBook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
