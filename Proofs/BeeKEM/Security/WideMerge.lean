module

public import Proofs.BeeKEM.Security.WideLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Feed (m q h : Nat) := Address m q h ⊕ Index m q h ⊕ Fin h

def use (i : Slot q) : Address m q h → Feed m q h
  | .inr (.inr (a, l)) =>
    if a < i then .inr (.inl (code m q h (focus a l)))
    else if a = i then .inr (.inr l)
    else .inl (focus a l)
  | a => .inr (.inl (code m q h a))

def undo (i : Slot q) : Feed m q h → Address m q h
  | .inl a => a
  | .inr (.inl j) => (code m q h).symm j
  | .inr (.inr l) => focus i l

theorem use_injective (i : Slot q) : Function.Injective (use (m := m) (h := h) i) := by
  suffices Function.LeftInverse (undo i) (use (m := m) (h := h) i) from this.injective
  intro a
  rcases a with u | ⟨j,l⟩ | ⟨j,l⟩
  · simp [use, undo]
  · simp [use, undo]
  · by_cases eq : j = i
    · subst j
      simp [use, undo, focus]
    · by_cases lt : j < i <;> simp [use, undo, eq, lt, focus]

abbrev Supply (P : Suite) (m q h : Nat) :=
  Names P m q h × (Index m q h → Batch.Pair P) × (Fin h → Batch.Pair P)

def merge (i : Slot q) (s : Supply P m q h) : Names P m q h :=
  fun a ↦ Sum.elim s.1 (Sum.elim s.2.1 s.2.2) (use i a)

theorem merge_old (i : Slot q) (s : Supply P m q h) {a : Address m q h} (ok : old i a) :
    merge i s a = s.2.1 (code m q h a) := by
  rcases a with u | ⟨j,l⟩ | ⟨j,l⟩
  · rfl
  · rfl
  · simp only [merge, use, ite_eq_left (show j < i from ok)]
    rfl

theorem merge_focus (i : Slot q) (s : Supply P m q h) (l : Fin h) :
    merge i s (focus i l) = s.2.2 l := by simp [merge, focus, use]

theorem merge_later {i j : Slot q} (lt : i < j) (s : Supply P m q h) (l : Fin h) :
    merge i s (focus j l) = s.1 (focus j l) := by simp [merge, focus, use, lt.ne', not_lt.mpr lt.le]

theorem stitch {I J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun s : (I → X) × (J → X) ↦ Sum.elim s.1 s.2)
      ((Measure.pi fun _ : I ↦ μ).prod (Measure.pi fun _ : J ↦ μ))
      (Measure.pi fun _ : I ⊕ J ↦ μ) := by
  have m := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : I ⊕ J ↦ X) (fun _ ↦ μ)
  have eq : ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J ↦ X)).symm =
      (fun s : (I → X) × (J → X) ↦ Sum.elim s.1 s.2) := by
    funext s a
    cases a <;> rfl
  rwa [eq] at m

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]

theorem merge_preserving (m h : Nat) (i : Slot q)
    (μ : Measure (Batch.Pair P)) [IsProbabilityMeasure μ] :
    MeasurePreserving (merge (P := P) i)
      ((Measure.pi fun _ : Address m q h ↦ μ).prod
        ((Measure.pi fun _ : Index m q h ↦ μ).prod (Measure.pi fun _ : Fin h ↦ μ)))
      (Measure.pi fun _ : Address m q h ↦ μ) := by
  let f : Address m q h ↪ Feed m q h := ⟨use i, use_injective i⟩
  exact (Batch.Pool.read_preserving f μ).comp
    ((stitch (I := Address m q h) (J := Index m q h ⊕ Fin h) μ).comp
      ((MeasurePreserving.id _).prod (stitch μ)))

end Proofs.BeeKEM.Security.Live.Wide
