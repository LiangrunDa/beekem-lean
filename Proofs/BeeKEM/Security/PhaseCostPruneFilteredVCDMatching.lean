module

public import Mathlib.Combinatorics.Hall.Finite
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDIdeal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

section Matching

variable {α β : Type} {B : Nat} {R : α → β → Prop}

def Thin (R : α → β → Prop) (B : Nat) :=
  ∀ (s : Finset α) (f : α → β), Set.InjOn f s → (∀ a ∈ s, R a (f a)) → s.card ≤ B

def CoveredBy (R : α → β → Prop) (s : Finset α) (t : Finset β) :=
  ∀ a b, R a b → a ∈ s ∨ b ∈ t

theorem CoveredBy.thin {s : Finset α} {t : Finset β} (cover : CoveredBy R s t)
    (le : s.card + t.card ≤ B) : Thin R B := by
  classical
  intro u f inj ok
  have small : (u \ s).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      obtain ⟨mem,off⟩ := Finset.mem_sdiff.mp ha
      exact (cover a _ (ok a mem)).resolve_left off
    intro a ha b hb eq
    exact inj (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 eq
  have h : u.card ≤ (u \ s).card + s.card := Finset.card_le_card_sdiff_add_card
  omega

variable [Fintype α] [Fintype β] [Nonempty β]

theorem Thin.cover (bound : Thin R B) :
    ∃ (s : Finset α) (t : Finset β), CoveredBy R s t ∧ s.card + t.card ≤ B := by
  classical
  by_contra no
  have large (s : Finset α) (t : Finset β) (h : CoveredBy R s t) :
      B < s.card + t.card :=
    lt_of_not_ge fun le ↦ no ⟨s,t,h,le⟩
  have wide : B < Fintype.card α := by
    simpa using large Finset.univ ∅ (fun _ _ _ ↦ Or.inl (Finset.mem_univ _))
  let d := Fintype.card α - (B+1)
  let N := fun a ↦ Finset.univ.filter (R a)
  let D : Finset (Fin d) := Finset.univ
  let A := fun a ↦ (N a).disjSum D
  have hall (u : Finset α) : u.card ≤ (u.biUnion A).card := by
    rcases u.eq_empty_or_nonempty with eq | ⟨x,hx⟩
    · simp [eq]
    let t := u.biUnion N
    have covered : CoveredBy R (Finset.univ \ u) t := by
      intro a b h
      by_cases mem : a ∈ u
      · exact Or.inr (Finset.mem_biUnion.mpr
          ⟨a,mem,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
      exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,mem⟩)
    have sub : t.disjSum D ⊆ u.biUnion A := by
      intro v hv
      cases v with
      | inl b =>
        obtain ⟨a,mem,h⟩ := Finset.mem_biUnion.mp (Finset.inl_mem_disjSum.mp hv)
        exact Finset.mem_biUnion.mpr ⟨a,mem,Finset.inl_mem_disjSum.mpr h⟩
      | inr i =>
        exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
    refine le_trans ?_ (Finset.card_le_card sub)
    have big := large _ _ covered
    have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ u)
    rw [Finset.card_disjSum,show D.card = d by simp [D]]
    rw [Finset.card_univ] at split
    omega
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let g : α → β := fun x ↦ (f x).elim id (fun _ ↦ Classical.arbitrary β)
  let s := Finset.univ.filter fun a ↦ f a = Sum.inl (g a)
  have eq {a : α} (ha : a ∈ s) : f a = Sum.inl (g a) := (Finset.mem_filter.mp ha).2
  have small : s.card ≤ B := by
    apply bound s g
    · intro a ha b hb same
      exact inj ((eq ha).trans ((congrArg Sum.inl same).trans (eq hb).symm))
    intro a ha
    have h := mem a
    rw [eq ha] at h
    exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)).2
  have incl : Finset.univ.image f ⊆ (s.image g).disjSum D := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    cases h : f a with
    | inl b =>
      have good : g a = b := by simp [g,h]
      have inside : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [good,h]⟩
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_image.mpr ⟨a,inside,good⟩)
    | inr i => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  have total := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Finset.card_disjSum,
    show D.card = d by simp [D]] at total
  have real : (s.image g).card ≤ s.card := Finset.card_image_le
  omega

theorem thin_iff : Thin R B ↔
    ∃ (s : Finset α) (t : Finset β), CoveredBy R s t ∧ s.card + t.card ≤ B :=
  ⟨Thin.cover,fun ⟨_,_,h,c⟩ ↦ h.thin c⟩

end Matching

section Catalogs

variable {m q k B N : Nat} {J : Partition (q+1) N}
    {T : Catalog m q} {xs : Set (Trace m)}

def connection (J : Partition (q+1) N) (k : Nat) (xs : Set (Trace m))
    (x y : Word m q) : Prop :=
  ∃ v ∈ xs, ∃ i, wallet q k v = x ∧ demand q (J.left i) (J.right i) v = y

theorem history_of_finset (s : Finset (Word m q)) (le : s.card ≤ B) :
    History (fun _ ↦ True) id (s : Set (Word m q)) (B+1) := by
  classical
  let f := Fintype.equivFin s
  have size : Fintype.card s ≤ B+1 := (Fintype.card_coe s).le.trans (le.trans (Nat.le_succ _))
  refine ⟨fun x ↦ if h : x ∈ s then (f ⟨x,h⟩).castLE size else 0,?_⟩
  intro x hx y hy eq c _
  change x ∈ s at hx
  change y ∈ s at hy
  simp only [dite_eq_left hx,dite_eq_left hy] at eq
  have same : (⟨x,hx⟩ : s) = ⟨y,hy⟩ :=
    f.injective (Fin.ext (congrArg (@Fin.val (B+1)) eq))
  exact congrFun (congrArg Subtype.val same) c

theorem thin_covers (h : Thin (connection J k xs) B) :
    ∃ T : Catalog m q, Small T (B+1) ∧ ∀ v ∈ xs, Covered J k T v := by
  obtain ⟨s,t,all,le⟩ := h.cover
  refine ⟨fun b ↦ if b then ↑t else ↑s,?_,fun v hv i ↦ all _ _ ⟨v,hv,i,rfl,rfl⟩⟩
  intro b
  cases b
  · exact history_of_finset s (by omega)
  exact history_of_finset t (by omega)

theorem Small.card (ok : Small T B) (b : Bool) :
    ∃ s : Finset (Word m q), (∀ x, x ∈ s ↔ x ∈ T b) ∧ s.card ≤ B := by
  classical
  obtain ⟨f,label⟩ := ok b
  let s := Finset.univ.filter fun x ↦ x ∈ T b
  have mem (x : Word m q) : x ∈ s ↔ x ∈ T b := by simp [s]
  refine ⟨s,mem,?_⟩
  have inj : Set.InjOn f s := by
    intro x hx y hy same
    exact funext fun c ↦ label _ ((mem _).mp hx) _ ((mem _).mp hy) same c trivial
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Small.thin (ok : Small T B) (all : ∀ v ∈ xs, Covered J k T v) :
    Thin (connection J k xs) (B+B) := by
  obtain ⟨s,l,a⟩ := ok.card false
  obtain ⟨t,r,b⟩ := ok.card true
  refine CoveredBy.thin (s := s) (t := t) ?_ (Nat.add_le_add a b)
  rintro _ _ ⟨v,hv,i,rfl,rfl⟩
  rw [l,r]
  exact all _ hv i

end Catalogs

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
