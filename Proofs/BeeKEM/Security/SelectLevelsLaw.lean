module

public import Proofs.BeeKEM.Security.SelectLevelsMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q)

theorem fromSlot_injective (j : Slot q) :
    Function.Injective (fromSlot (h := h) M j) := by
  suffices Function.LeftInverse (undo j) (fromSlot (h := h) M j) from this.injective
  intro a
  unfold fromSlot
  split
  · rcases a with u | ⟨i,l⟩ | ⟨i,l⟩
    · simp [use, undo]
    · simp [use, undo]
    · by_cases eq : i = j
      · subst i
        simp [use, undo, focus]
      · by_cases lt : i < j <;> simp [use, undo, eq, lt, focus]
  · rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]

theorem assign_preserving (h : Nat) (j : Slot q)
    (μ : Measure (Batch.Pair P)) [IsProbabilityMeasure μ] :
    MeasurePreserving (assign (P := P) M j)
      ((Measure.pi fun _ : Address m q h ↦ μ).prod
        ((Measure.pi fun _ : Index m q h ↦ μ).prod (Measure.pi fun _ : Fin h ↦ μ)))
      (Measure.pi fun _ : Address m q h ↦ μ) := by
  let f : Address m q h ↪ Feed m q h := ⟨fromSlot M j, fromSlot_injective M j⟩
  exact (Batch.Pool.read_preserving f μ).comp
    ((stitch (I := Address m q h) (J := Index m q h ⊕ Fin h) μ).comp
      ((MeasurePreserving.id _).prod (stitch μ)))

section Product

variable {A B I : Type} [MeasurableSpace A] [MeasurableSpace B] [Fintype I]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pair_pick (f : A → A → A) (g : B → B → B)
    (left : MeasurePreserving (fun x : A × A ↦ f x.1 x.2) (μ.prod μ) μ)
    (right : MeasurePreserving (fun x : B × B ↦ g x.1 x.2) (ν.prod ν) ν) :
    MeasurePreserving (fun x : (A × B) × (A × B) ↦ (f x.1.1 x.2.1,g x.1.2 x.2.2))
      ((μ.prod ν).prod (μ.prod ν)) (μ.prod ν) :=
  (left.prod right).comp (Batch.Pool.regroup μ ν μ ν)

theorem pi_pick (f : I → A → A → A)
    (each : ∀ i, MeasurePreserving (fun x : A × A ↦ f i x.1 x.2) (μ.prod μ) μ) :
    MeasurePreserving (fun x : (I → A) × (I → A) ↦ fun i ↦ f i (x.1 i) (x.2 i))
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) (Measure.pi fun _ ↦ μ) :=
  (measurePreserving_pi (fun _ : I ↦ μ.prod μ) (fun _ ↦ μ)
    (f := fun i (x : A × A) ↦ f i x.1 x.2) each).comp
      ((measurePreserving_arrowProdEquivProdArrow A A I (fun _ ↦ μ) (fun _ ↦ μ)).symm _)

theorem single_pick (i : Slot q) (f : A → A → A)
    (ok : MeasurePreserving (fun x : A × A ↦ f x.1 x.2) (μ.prod μ) μ) :
    MeasurePreserving (fun x : (Slot q → A) × A ↦ Function.update x.1 i (f (x.1 i) x.2))
      ((Measure.pi fun _ ↦ μ).prod μ) (Measure.pi fun _ ↦ μ) := by
  let ρ := Measure.pi fun _ : Fin q ↦ μ
  let split := measurePreserving_piFinSuccAbove (fun _ : Slot q ↦ μ) i
  have perm : MeasurePreserving (fun x : (A × (Fin q → A)) × A ↦ ((x.1.1,x.2),x.1.2))
      ((μ.prod ρ).prod μ) ((μ.prod μ).prod ρ) :=
    ((measurePreserving_prodAssoc μ μ ρ).symm _).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ρ μ))
  let join := (ok.prod (MeasurePreserving.id ρ)).comp (perm.comp (split.prod (MeasurePreserving.id μ)))
  have eq : (fun x : (Slot q → A) × A ↦ Function.update x.1 i (f (x.1 i) x.2)) =
      fun x ↦ (MeasurableEquiv.piFinSuccAbove (fun _ : Slot q ↦ A) i).symm
        (f (x.1 i) x.2,fun j ↦ x.1 (i.succAbove j)) := by
    funext x
    apply (MeasurableEquiv.piFinSuccAbove (fun _ : Slot q ↦ A) i).injective
    rw [MeasurableEquiv.apply_symm_apply]
    refine Prod.ext (Function.update_self ..) ?_
    funext j
    exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
  rw [eq]
  exact (split.symm _).comp join

end Product

variable [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem extra_preserving (i : Slot q) (l : Fin h) :
    let law := Batch.Pool.extras (P := P) S.keys S.coins (count m q h)
    MeasurePreserving (fun x : Batch.Pool.Extra P (count m q h) ×
        Batch.Pool.Extra P (count m q h) ↦
      (x.2.1,fun r ↦ if shared M i l r then x.2.2 r else x.1.2 r)) (law.prod law) law := by
  intro law
  refine pair_pick (Measure.pi fun _ : Index m q h ↦ S.keys)
    (Measure.pi fun _ : Index m q h ↦ S.coins) (fun _ y ↦ y)
    (fun x y r ↦ if shared M i l r then y r else x r) measurePreserving_snd ?_
  apply pi_pick S.coins (fun r x y ↦ if shared M i l r then y else x)
  intro r
  by_cases yes : shared M i l r = true
  · simp only [yes,↓reduceIte]
    exact measurePreserving_snd
  simp only [yes]
  exact measurePreserving_fst

section
variable (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
include independent

theorem mix_preserving (h : Nat) (i : Slot q) :
    MeasurePreserving (fun x : Row P m q h × Row P m q h ↦ mixRow M i x.1 x.2)
      ((rowLaw S m q h).prod (rowLaw S m q h)) (rowLaw S m q h) := by
  refine pair_pick S.root (extrasLaw S m q h)
    (fun x y ↦ (y.1,x.2))
    (fun x y l ↦ ((y l).1,fun r ↦ if shared M i l r then (y l).2 r else (x l).2 r)) ?_ ?_
  · rw [independent]
    exact pair_pick (S.pairs.map Prod.fst) S.pairs (fun _ y ↦ y) (fun x _ ↦ x)
      measurePreserving_snd measurePreserving_fst
  exact pi_pick (Batch.Pool.extras (P := P) S.keys S.coins (count m q h))
    (fun l x y ↦ (y.1,fun r ↦ if shared M i l r then y.2 r else x.2 r))
    (extra_preserving M S i)

theorem refresh_preserving (h : Nat) (i : Slot q) :
    MeasurePreserving (refresh M i) ((draws S m q h).prod (freshLaw S m q h)) (draws S m q h) := by
  let d := (Measure.pi fun _ : Index m q h ↦ S.pairs).prod (Measure.pi fun _ : Fin h ↦ S.pairs)
  exact ((assign_preserving M h i S.pairs).prod
    (single_pick (rowLaw S m q h) i (mixRow M i) (mix_preserving M S independent h i))).comp
    (Batch.Pool.regroup (namesLaw S m q h) (rowsLaw S m q h) d (rowLaw S m q h))

end

variable {K : Keys P} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem scene_preserving (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs) (n h : Nat) (i : Slot q) :
    MeasurePreserving (scene M K i) (samples S n m q h) (sideLaw S n m q h) := by
  let t := Position.block (uniform n) (q+1)
  have rearrange := intoFirst (draws S m q h) t (uniform n) (freshLaw S m q h)
  have side := (take_preserving S n m q h false).prod (MeasurePreserving.id (freshLaw S m q h))
  exact (((refresh_preserving M S independent h i).prod (MeasurePreserving.id t)).prod
    (MeasurePreserving.id (uniform n))).comp (rearrange.comp (side.comp (parts_preserving S v n m q h)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
