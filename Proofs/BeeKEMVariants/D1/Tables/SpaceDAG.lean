module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceVersions

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

variable (e : ℕ → Fin Q)

def headTable (n : ℕ) (s : View) :=
  s.image fun i ↦ (e i,D1Path.label (root tr e n i))

structure DAG (n : ℕ) (s : View) : Prop where
  headers : (headTable tr e n s).card = s.card
  branches : (edges tr e n s).card = parentsCount tr n s
  leaves : ((alive tr n s).image e).card = (alive tr n s).card
  single : Single (edges tr e n s)
  exact : ∀ i ∈ s, ∀ w : Node (Symbol Q M),
    (e i,D1Path.label w) ∈ headTable tr e n s ∧
    Uses ((alive tr n s).image e) (edges tr e n s) w ↔ w = root tr e n i

theorem dag (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s) (distinct : Address.Distinct e s) :
    DAG tr e n s := by
  obtain ⟨single,cnt⟩ := edge_table tr e le sub distinct
  refine ⟨?_,cnt,?_,single,?_⟩
  · apply Finset.card_image_of_injOn
    intro i hi j hj eq
    exact distinct i hi j hj (Prod.mk.inj eq).1
  · apply Finset.card_image_of_injOn
    intro i hi j hj eq
    exact distinct i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 eq
  intro i hi w
  have uses := roots tr e le sub closed hi
  constructor
  · rintro ⟨h,hv⟩
    obtain ⟨j,hj,pair⟩ := Finset.mem_image.mp h
    obtain ⟨slot,ref⟩ := Prod.mk.inj pair
    have eq := distinct j hj i hi slot
    subst j
    exact unique single hv uses ref.symm
  rintro rfl
  exact ⟨Finset.mem_image_of_mem _ hi,uses⟩

theorem resident {z : D1Access.Site Q M P W} (le : n ≤ Q)
    (sub : s ⊆ (tr.base n).state.hist.seen)
    (ok : D1Access.Stored tr e n x s z) (graph : DAG tr e n s) (hi : i ∈ s) :
    ∃ cell, z.entry (e i) = some cell ∧ ∀ w : Node (Symbol Q M),
      (e i,D1Path.label w) ∈ headTable tr e n s ∧
      Uses ((alive tr n s).image e) (edges tr e n s) w ↔ w = cell.frame.out.root := by
  obtain ⟨cell,hit,rootEq⟩ := stored_root tr e le sub ok hi
  refine ⟨cell,hit,fun w ↦ ?_⟩
  rw [rootEq,graph.exact i hi]

theorem retains (early : j ≤ n) (le : n ≤ Q)
    (sub : s ⊆ (tr.base j).state.hist.seen)
    {t : View} (more : s ⊆ t) :
    headTable tr e j s ⊆ headTable tr e n t ∧ edges tr e j s ⊆ edges tr e n t ∧
    ((alive tr j s).image e) ⊆ (alive tr n t).image e := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨i,more h,by
      simp only [root,archived tr early le (sub h)]⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h,dirty⟩ := Finset.mem_sigma.mp hv
    have eq := archived tr early le (sub h)
    exact Finset.mem_image.mpr ⟨v,Finset.mem_sigma.mpr ⟨more h, by rw [eq]; exact dirty⟩,by
      simp only [edge,eq]⟩
  apply Finset.image_mono
  intro i hi
  obtain ⟨h,live⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨more h,by
    rw [(Home.progress tr early le).hist.event i (sub h)]
    exact live⟩

end BeeKEMVariants.Dynamic.Space
