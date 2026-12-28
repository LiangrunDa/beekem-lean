module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRotateSteps

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Empirical

namespace Paired

open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Tally (yes distance)

variable {I V : Type} [Fintype I] {s n a l : Nat}
    {g : I → ℤ} {p : Bool → I → Bool} {x : Fin n → I}

namespace Rotation

variable {r t : Nat}

abbrev Grid (I : Type) (s n : Nat) := Fin (2*s) → Row I n

noncomputable def unchanged (R : Grid I s n → Nat → Nat → Prop) :
    Finset (Grid I s n) := by
  classical
  exact univ.filter fun y ↦ Stable (2*s) n (R y)

variable {R : Grid I s n → Nat → Nat → Prop} {y : Grid I s n}

theorem mem_unchanged : y ∈ unchanged R ↔ Stable (2*s) n (R y) := by
  classical
  simp only [unchanged,mem_filter,mem_univ,true_and]

def Most (R : Grid I s n → Nat → Nat → Prop) :=
  3*Fintype.card (Grid I s n) ≤ 4*(unchanged R).card

def Often (R : Grid I s n → Nat → Nat → Prop) :=
  Fintype.card (Grid I s n) < 4*(unchanged R).card

theorem Most.often (ok : Most R) (pos : 0 < Fintype.card I) : Often R := by
  have h : 0 < Fintype.card (Grid I s n) := by
    let _ := Fintype.card_pos_iff.mp pos
    exact Fintype.card_pos
  unfold Most at ok
  unfold Often
  omega

variable [Fintype V] {P : V → Bool → I → Bool}

def accepts (P : V → Bool → I → Bool) (a : Nat) (R : Grid I s n → Nat → Nat → Prop) :=
  ∀ y r t, (∀ v, test a n r t (matrix (P v) y)) → R y r t

theorem sufficient (pos : 0 < Fintype.card I) (hn : 0 < n) (large : 32*a^2 ≤ n)
    (wide : 4*Fintype.card V ≤ 2^(2*s))
    (all : accepts P a R) (low : ∀ v, a*distance (P v) ≤ Fintype.card I) : Most R := by
  classical
  obtain ⟨B,size,acc⟩ := uniform P pos hn large (2*s)
  have small := quarter size wide
  have sub : (unchanged R)ᶜ ⊆ B := by
    intro y m
    by_contra out
    have yes (r t) : R y r t :=
      all y r t (fun v ↦ all_steps pos hn (acc y out v) (low v) r t)
    exact mem_compl.mp m (mem_unchanged.mpr fun _ _ ↦ ⟨fun _ ↦ yes _ _,fun _ ↦ yes _ _⟩)
  have sm := card_le_card sub
  rw [card_compl] at sm
  unfold Most Grid at *
  omega

theorem extract (pos : 0 < Fintype.card I) (hn : 0 < n) (large : 32*a^2 ≤ n)
    (wide : 4*Fintype.card V ≤ 2^(2*s))
    (all : accepts P a R)
    (one : ∀ y, R y 0 0 → ∃ v, test a n 0 0 (matrix (P v) y))
    (glue : ∀ y r, R y r n ↔ R y (r+1) 0)
    (pass : Often R) : ∃ v, a*distance (P v) ≤ 3*Fintype.card I := by
  obtain ⟨B,size,acc⟩ := uniform P pos hn large (2*s)
  have sub : ¬unchanged R ⊆ B := fun inc ↦ pass.not_ge
    ((Nat.mul_le_mul_left _ (card_le_card inc)).trans (quarter size wide))
  obtain ⟨y,h,out⟩ := not_subset.mp sub
  have last := all y (2*s) 0 (fun v ↦ end_step pos (acc y out v))
  have first := ((mem_unchanged.mp h).ends (glue y)).mpr last
  obtain ⟨v,success⟩ := one y first
  exact ⟨v,start_step hn (acc y out v) success⟩

end Rotation

end Paired

end Empirical

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
