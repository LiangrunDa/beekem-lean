module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoSkip

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {M : Finset U} {i j : Nat} {xs : List Nat} {keep : Nat → Bool}

def Skippable (N : Network U P) (M : Finset U) (xs : List Nat) (j : Nat) : Prop :=
  N.isUpdate j = true ∨
    ∃ y p, N.msg j = .add y p ∧ y ∈ M ∧ ∀ k ∈ xs, j < k → ¬ (N.msg k).Removes y

omit [DecidableEq U] in
theorem Skippable.tail (skip : Skippable N M (i :: xs) j) : Skippable N M xs j := by
  rcases skip with up|⟨y,k,add,mem,kept⟩
  · exact .inl up
  exact .inr ⟨y,k,add,mem,fun l hl ↦ kept _ (List.mem_cons_of_mem _ hl)⟩

theorem Skippable.effect (skip : Skippable N M (j :: xs) j) (ready : Ready u t)
    (fixed : Fixed u (N.msg j)) (lt : ∀ a ∈ xs, j < a) (d : Nat) :
    let b := Batch.applyOne t (N.msg j)
    Layout.Before (layout u d t) (layout u d b) ∨
      ∃ y ∈ M, Together u y d b ∧ ∀ z ∈ xs.map N.msg, ¬ z.Removes y := by
  intro b
  rcases skip with update|⟨y,k,add,mem,kept⟩
  · left
    unfold b
    rw [ready.observe_one fixed d]
    cases eq : N.msg j with
    | update => exact Layout.Before.refl _
    | _ => simp [Network.isUpdate,eq] at update
  rw [add] at fixed
  have ne : u ≠ y := fixed.1
  by_cases out : t.key y = none
  · rcases Nat.eq_zero_or_pos (room u d t) with zero|pos
    · left
      unfold b
      rw [add,ready.observe_one fixed d]
      exact skip_full zero out _
    obtain ⟨_,fit⟩ := ready.fits
    refine .inr ⟨y,mem,?_,?_⟩
    · unfold b
      rw [add,Batch.applyOne,ite_eq_left out]
      exact (room.add fit.perfect ready.packed ready.unique fit.space ready.live out ne k d).2.mpr pos
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact kept _ (List.mem_cons_of_mem _ ha) (lt a ha)
  · left
    unfold b
    rw [add,Batch.applyOne,ite_eq_right out]
    exact Layout.Before.refl _

end Proofs.BeeKEM.Security.Proximity
