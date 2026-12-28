module

public import Proofs.BeeKEM.Security.WideLaw
public import Proofs.BeeKEM.Security.JointCorrect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Correct

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Suite} {m q h : Nat}

def message (x : Draw P m q h) (i : Slot q) (l : Fin h) : Batch.Root.Origin P :=
  if hl : l.val + 1 < h then
    let next := x.1 (focus i ⟨l.val + 1, hl⟩)
    (next.1, next)
  else (x.2 i).1

def drawFor (i : Slot q) (l : Fin h) (a : Address m q h)
    (x : Draw P m q h) : OneSession.Joint.Draw P :=
  (message x i l, ((x.1 (focus i l), fun _ ↦ table x a),
    fun _ ↦ ((x.2 i).2 l).2 (code m q h a)))

def check (x : Draw P m q h) (i : Slot q) (l : Fin h) (a : Address m q h) : Trial P :=
  ⟨P.share (table x a) (x.1 (focus i l)).2, (message x i l).2.2,
    ((x.2 i).2 l).2 (code m q h a)⟩

def Good (x : Draw P m q h) : Prop :=
  ∀ i l a, old i a → (check x i l a).ok

theorem focus_ne {i : Slot q} {a : Address m q h} (ha : old i a) (l : Fin h) :
    focus i l ≠ a := by
  rintro rfl
  exact (lt_irrefl i) ha

theorem focus_next (i : Slot q) (l : Fin h) (lt : l.val + 1 < h) :
    focus (m := m) i ⟨l.val + 1, lt⟩ ≠ focus i l := by
  intro eq
  have ne := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).2
  exact Nat.succ_ne_self l.val (congrArg Fin.val ne)

section Coordinates

variable {I J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem extract (i : I) (e : J ↪ I) (apart : ∀ j, i ≠ e j) :
    MeasurePreserving (fun x : I → X ↦ (x i, fun j ↦ x (e j)))
      (Measure.pi fun _ : I ↦ μ) (μ.prod (Measure.pi fun _ : J ↦ μ)) := by
  let f : Unit ⊕ J ↪ I :=
    ⟨Sum.elim (fun _ ↦ i) e, by
      rintro (_ | j) (_ | k) eq
      · rfl
      · exact (apart k eq).elim
      · exact (apart j eq.symm).elim
      · exact congrArg Sum.inr (e.injective eq)⟩
  have split := measurePreserving_sumPiEquivProdPi (X := fun _ : Unit ⊕ J ↦ X) (fun _ ↦ μ)
  exact ((measurePreserving_funUnique μ Unit).prod (MeasurePreserving.id _)).comp
    (split.comp (Batch.Pool.read_preserving f μ))

theorem extract_two (a b : I) (ne : a ≠ b) :
    MeasurePreserving (fun x : I → X ↦ (x a, x b))
      (Measure.pi fun _ : I ↦ μ) (μ.prod μ) := by
  let e : Unit ↪ I := ⟨fun _ ↦ b, fun _ _ _ ↦ Subsingleton.elim ..⟩
  exact ((MeasurePreserving.id μ).prod (measurePreserving_funUnique μ Unit)).comp
    (extract μ a e (fun _ ↦ ne))

theorem extract_three (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    MeasurePreserving (fun x : I → X ↦ (x a, x b, x c))
      (Measure.pi fun _ : I ↦ μ) (μ.prod (μ.prod μ)) := by
  let e : Unit ⊕ Unit ↪ I :=
    ⟨Sum.elim (fun _ ↦ b) (fun _ ↦ c), by
      rintro (_ | _) (_ | _) eq
      · rfl
      · exact (bc eq).elim
      · exact (bc eq.symm).elim
      · rfl⟩
  have apart : ∀ j, a ≠ e j := by rintro (_ | _); exact ab; exact ac
  exact ((MeasurePreserving.id μ).prod
    (extract_two μ (Sum.inl ()) (Sum.inr ()) (by simp))).comp (extract μ a e apart)

end Coordinates

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem coin_preserving (l : Fin h) (a : Address m q h) :
    MeasurePreserving
      (fun y : Extras P m q h ↦ fun _ : Fin 1 ↦ (y l).2 (code m q h a))
      (extrasLaw S m q h) (Measure.pi fun _ : Fin 1 ↦ S.coins) := by
  have row := measurePreserving_eval (fun _ : Fin h ↦
    Batch.Pool.extras (P := P) S.keys S.coins (count m q h)) l
  exact (Sources.marginal S.coins (code m q h a)).comp (measurePreserving_snd.comp row)

theorem pair_preserving :
    MeasurePreserving (fun y : Batch.Pair P × Batch.Pair P ↦ (y.1, fun _ : Fin 1 ↦ y.2.1))
      (S.pairs.prod S.pairs) (S.pairs.prod (Measure.pi fun _ : Fin 1 ↦ S.pairs.map Prod.fst)) := by
  have pk : MeasurePreserving Prod.fst S.pairs (S.pairs.map Prod.fst) := ⟨measurable_fst, rfl⟩
  exact (MeasurePreserving.id _).prod (((measurePreserving_funUnique _ (Fin 1)).symm _).comp pk)

end Proofs.BeeKEM.Security.Live.Wide.Correct
