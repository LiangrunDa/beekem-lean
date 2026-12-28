module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

namespace Portions

variable {X V : Type} {A B : Finset X} {D : Finset V} {x y : X} {v w : V}
    {ok : X → V → Prop} {c f : X → Option V} {e n m l : Nat}

noncomputable def block (ok : X → V → Prop) (A : Finset X) (v : V) : Finset X := by
  classical
  exact A.filter fun x ↦ ok x v

theorem mem_block : x ∈ block ok A v ↔ x ∈ A ∧ ok x v := by
  classical
  simp only [block,mem_filter]

noncomputable def group (c : X → Option V) (A : Finset X) (v : V) : Finset X := by
  classical
  exact A.filter fun x ↦ c x = some v

theorem mem_group : x ∈ group c A v ↔ x ∈ A ∧ c x = some v := by
  classical
  simp only [group,mem_filter]

noncomputable def tail (c : X → Option V) (A : Finset X) (e : Nat) : Finset X := by
  classical
  exact A.filter fun x ↦ ∀ v, c x = some v → (group c A v).card ≤ e

theorem mem_tail : x ∈ tail c A e ↔
    x ∈ A ∧ ∀ v, c x = some v → (group c A v).card ≤ e := by
  classical
  simp only [tail,mem_filter]

theorem tail_mono (le : e ≤ n) : tail c A e ⊆ tail c A n := by
  intro x h
  obtain ⟨mem,low⟩ := mem_tail.mp h
  exact mem_tail.mpr ⟨mem,fun _ eq ↦ (low _ eq).trans le⟩

noncomputable def missed (ok : X → V → Prop) (A : Finset X) (D : Finset V) :
    Finset X := by
  classical
  exact A.filter fun x ↦ ¬ ∃ v ∈ D, ok x v

theorem mem_missed :
    x ∈ missed ok A D ↔ x ∈ A ∧ ¬ ∃ v ∈ D, ok x v := by
  classical
  simp only [missed,mem_filter]

structure Good (ok : X → V → Prop) (A : Finset X) (c : X → Option V) : Prop where
  sound : ∀ x ∈ A, ∀ v, c x = some v → ok x v
  same : ∀ x y, (∀ v, ok x v ↔ ok y v) → c x = c y
  small : ∀ e v, (block ok (tail c A e) v).card ≤ e

theorem Good.none (h : Good ok A c) (m : x ∈ A) :
    c x = none ↔ ¬ ∃ v, ok x v := by
  constructor
  · rintro no ⟨v,yes⟩
    have mem : x ∈ block ok (tail c A 0) v :=
      mem_block.mpr ⟨mem_tail.mpr ⟨m,fun _ eq ↦ by simp [no] at eq⟩,yes⟩
    exact (card_pos.mpr ⟨x,mem⟩).not_ge (h.small 0 v)
  intro no
  cases eq : c x with
  | none => rfl
  | some v => exact (no ⟨v,h.sound x m v eq⟩).elim

theorem tail_zero (c : X → Option V) (A : Finset X) :
    x ∈ tail c A 0 ↔ x ∈ A ∧ c x = none := by
  rw [mem_tail]
  refine and_congr_right fun m ↦ ⟨fun low ↦ ?_,?_⟩
  · cases eq : c x with
    | none => rfl
    | some v =>
      exact ((card_pos.mpr ⟨x,mem_group.mpr ⟨m,eq⟩⟩).not_ge (low v eq)).elim
  intro no v eq
  simp [no] at eq

end Portions

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
