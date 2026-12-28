module

public import Proofs.BeeKEM.Security.SelectLevelsFoldForkWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Components

open Relation (ReflTransGen)
variable {G : V → V → Prop} {u w : V} {f : V → Bool} {C : V → Finset (V → Bool)}
    {l : Nat}

def same (G : V → V → Prop) (v w : V) := ReflTransGen G v w ∧ ReflTransGen G w v

def inside (R : V → Bool → X → Prop) (G : V → V → Prop) (v w : V) (b : Bool) (x : X) :=
  same G v w ∧ R w b x

def agrees (R : V → Bool → X → Prop) (G : V → V → Prop) (x : X) :=
  ∀ v w, R v true x → R w false x → ReflTransGen G v w

def last (R : V → Bool → X → Prop) (G : V → V → Prop) (x : X) (v : V) :=
  R v true x ∧ ∀ w, R w true x → ReflTransGen G v w → ReflTransGen G w v

theorem terminal [Fintype V] (G : V → V → Prop) (yes : ∃ v, R v true x) :
    ∃ v, last R G x v := by
  classical
  let S := univ.filter fun v ↦ R v true x
  let before := fun v ↦ univ.filter fun u ↦ ReflTransGen G u v
  have some : S.Nonempty := by
    obtain ⟨v,ok⟩ := yes
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  obtain ⟨v,mem,largest⟩ := exists_max_image S (fun v ↦ (before v).card) some
  refine ⟨v,(mem_filter.mp mem).2,fun w hw path ↦ ?_⟩
  have sub : before v ⊆ before w :=
    fun _ h ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans path⟩
  have eq := eq_of_subset_of_card_le sub (largest w (mem_filter.mpr ⟨mem_univ _,hw⟩))
  have back : w ∈ before v := by
    rw [eq]
    exact mem_filter.mpr ⟨mem_univ _,.refl⟩
  exact (mem_filter.mp back).2

noncomputable def extend (G : V → V → Prop) (v : V) (f : V → Bool) (w : V) : Bool := by
  classical
  exact if ReflTransGen G v w then if ReflTransGen G w v then f w else false else true

theorem extend_fits (ord : agrees R G x) (top : last R G x v) (ok : fits (inside R G v) f x) :
    fits R (extend G v f) x := by
  intro w b need
  unfold extend
  cases b with
  | true =>
    split
    · next path =>
      have back := top.2 w need path
      rw [ite_eq_left back]
      exact ok w true ⟨⟨path,back⟩,need⟩
    rfl
  | false =>
    have path := ord v w top.1 need
    rw [ite_eq_left path]
    split
    · next back => exact ok w false ⟨⟨path,back⟩,need⟩
    rfl

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
