module

public import Proofs.BeeKEM.Security.SelectLevelsMerge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Criterion

abbrev Offers (X : Type) (m q h : Nat) := X → Evidence m q h → Profile m q → Prop

namespace Offers

variable {X : Type} (R : Offers X m q h) {i : Slot q}

def sees (p : Evidence m q h → Profile m q → Prop) : Set X :=
  {x | ∃ E M, R x E M ∧ p E M}

def clash : Set (X × X) :=
  {p | ∃ E M F N, R p.1 E M ∧ R p.2 F N ∧
    ¬ (E.Valid (M.merge N) ∧ F.Valid (M.merge N))}

theorem clash_swap {x y : X} (bad : (x,y) ∈ clash R) : (y,x) ∈ clash R := by
  obtain ⟨E,M,F,N,l,r,no⟩ := bad
  refine ⟨F,N,E,M,r,l,?_⟩
  rw [Profile.merge_comm,and_comm]
  exact no

def hits := sees R (fun _ _ ↦ True)

variable (B : Boundary m h i)

def requests (c : B.Next) := sees R (fun _ M ↦ B.wants c M)

def denied (c : B.Next) := sees R (fun E _ ↦ ¬ extendAt i B.val c.val E)

def Deep (i : Slot q) : Prop := ∀ x E M, R x E M → h ≤ M.keep i

theorem first (deep : Deep R i) :
    Rectangles.First (requests R B) (denied R B) (hits R) (clash R) := by
  intro V sub nonempty
  let T := {M | ∃ x ∈ V, ∃ E, R x E M}
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨E,M,atX,_⟩ := sub hx
  obtain ⟨c,⟨D,⟨y,hy,F,atY⟩,want⟩,early⟩ :=
    B.earliest T ⟨M,⟨x,hx,E,atX⟩,deep x E M atX⟩
  have step : (V ∩ requests R B c) ×ˢ (V ∩ denied R B c) ⊆ clash R := by
    rintro ⟨a,b⟩ ⟨⟨ha,G,N,src,ask⟩,hb,H,L,dest,fail⟩
    exact ⟨G,N,H,L,src,dest,fun both ↦ fail
      (early N ⟨a,ha,G,src⟩ L ⟨b,hb,H,dest⟩ ask H both.2)⟩
  refine ⟨c,⟨y,hy,F,D,atY,want⟩,step,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  exact clash_swap R (x := b) (y := a) (step ⟨hb,ha⟩)

variable [MeasurableSpace X]

def Observable : Prop := ∀ p, MeasurableSet (sees R p)

theorem square (deep : Deep R i) (obs : Observable R) (μ : Measure X) [IsFiniteMeasure μ]
    {δ : ℝ≥0∞} (high : ∀ c, δ ≤ μ (denied R B c)) :
    δ^2 ≤ (μ.prod μ) (clash R) := by
  classical
  let _ := Fintype.ofFinite B.Next
  have all (c) : hits R ∩ denied R B c = denied R B c := by
    refine Set.inter_eq_right.mpr ?_
    rintro x ⟨E,M,record,_⟩
    exact ⟨E,M,record,trivial⟩
  refine (Rectangles.square (requests R B) (denied R B) (fun _ ↦ obs _) (fun _ ↦ obs _)
    Finset.univ (obs _) (fun _ _ ↦ Finset.mem_univ _) ?_ (first R B deep)).trans
    (measure_mono Set.inter_subset_right)
  intro c
  exact (high c).trans_eq (congrArg μ (all c).symm)

theorem measurable_clash (obs : Observable R) : MeasurableSet (clash R) := by
  have : Countable (Profile m q) :=
    Function.Injective.countable (f := fun M : Profile m q ↦ (M.initial,M.keep))
      (by rintro ⟨a,b⟩ ⟨c,d⟩ eq; cases eq; rfl)
  let failed (M N : Profile m q) := sees R (fun E D ↦ D = M ∧ ¬ E.Valid (M.merge N))
  let given (M : Profile m q) := sees R (fun _ D ↦ D = M)
  have eq : clash R = ⋃ M, ⋃ N, (failed M N ×ˢ given N) ∪ (given M ×ˢ failed N M) := by
    ext ⟨x,y⟩
    simp only [Set.mem_iUnion,Set.mem_union,Set.mem_prod]
    constructor
    · rintro ⟨E,M,F,N,l,r,no⟩
      refine ⟨M,N,?_⟩
      by_cases ok : E.Valid (M.merge N)
      · exact .inr ⟨⟨E,M,l,rfl⟩,F,N,r,rfl,fun yes ↦ no ⟨ok,by rwa [Profile.merge_comm]⟩⟩
      exact .inl ⟨⟨E,M,l,rfl,ok⟩,F,N,r,rfl⟩
    rintro ⟨M,N,(⟨⟨E,D,l,rfl,no⟩,F,J,r,rfl⟩|⟨⟨E,D,l,rfl⟩,F,J,r,rfl,no⟩)⟩
    · exact ⟨E,D,F,J,l,r,fun pair ↦ no pair.1⟩
    exact ⟨E,D,F,J,l,r,fun pair ↦ no (by rw [Profile.merge_comm]; exact pair.2)⟩
  rw [eq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    ((obs _).prod (obs _)).union ((obs _).prod (obs _))

end Offers

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
