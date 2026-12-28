module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBlockGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Components

open Relation (ReflTransGen)
variable {G : V → V → Prop} {u w : V} {f : V → Bool} {C : V → Finset (V → Bool)}
    {l : Nat}

def Local (R : V → Bool → X → Prop) (A : Finset X) (e l : Nat) :=
  ∀ v, ∃ D : Finset (V → Bool), D.card ≤ l ∧
    (missed (inside R (graph R A e) v) A D).card ≤ e

theorem restrict (cheap : D.card ≤ l) (few : (missed R A D).card ≤ e) :
    Local R A e l := fun v ↦ ⟨D,cheap,(card_le_card (project _ v)).trans few⟩

variable [Fintype V]

theorem Local.join (ok : Local R A e l) :
    ∃ D : Finset (V → Bool), D.card ≤ Fintype.card V * l + 1 ∧
      (missed R A D).card ≤ (Fintype.card V ^ 2 + Fintype.card V)*e := by
  choose C cheap few using ok
  refine ⟨merge (graph R A e) C,size _ cheap,(cost few).trans ?_⟩
  rw [add_mul]
  exact Nat.add_le_add_right (rare_edges ..) _

noncomputable def block (G : V → V → Prop) (v : V) : Finset V := by
  classical
  exact univ.filter (same G v)

theorem mem_block : w ∈ block G v ↔ same G v w := by
  classical
  simp [block]

def consistent (R : V → Bool → X → Prop) (x : X) := ∀ v, R v true x → ¬ R v false x

theorem solve_block (G : V → V → Prop) (v : V) :
    ∃ D : Finset (V → Bool), D.card ≤ 2^(block G v).card ∧
      ∀ x, consistent R x → ∃ f ∈ D, fits (inside R G v) f x := by
  classical
  let bits := fun (T : Finset V) (w : V) ↦ decide (w ∈ T)
  refine ⟨(block G v).powerset.image bits,card_image_le.trans_eq (card_powerset _),?_⟩
  intro x ok
  let T := (block G v).filter fun w ↦ R w true x
  refine ⟨bits T,mem_image_of_mem _ (mem_powerset.mpr (filter_subset _ _)),?_⟩
  rintro w (_|_) ⟨mem,must⟩
  · exact decide_eq_false (fun h : w ∈ T ↦ ok w (mem_filter.mp h).2 must)
  exact decide_eq_true (mem_filter.mpr ⟨mem_block.mpr mem,must⟩)

theorem of_small (bound : ∀ v, 2^(block (graph R A e) v).card ≤ l)
    (good : ∀ x ∈ A, consistent R x) : Local R A e l := by
  intro v
  obtain ⟨D,cheap,ok⟩ := solve_block (R := R) (graph R A e) v
  refine ⟨D,cheap.trans (bound v),?_⟩
  have empty : missed (inside R (graph R A e) v) A D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨mem,no⟩ := mem_missed.mp h
    exact no (ok x (good x mem))
  rw [empty,card_empty]
  exact Nat.zero_le _

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
