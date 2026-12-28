module

public import Proofs.BeeKEM.Security.PathBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path

open MeasureTheory IdealSecret

abbrev Layer (P : Suite) (r : Nat) :=
  (Pair P × (Fin r → P.PK)) × (Fin r → P.Coins)

abbrev Layers (P : Suite) {h : Nat} (width : Fin h → Nat) :=
  ∀ i, Layer P (width i)

abbrev Input (P : Suite) (W : Type) {h : Nat} (width : Fin h → Nat) :=
  (Root.Origin P × W) × Layers P width

variable {P : Suite} {W : Type} {h n r : Nat} {width : Fin h → Nat}

def strip (a : Block P r) : Layer P r := ((a.1.1, fun i ↦ (a.1.2 i).1), a.2.2)

def project (x : Sample P W n width) : Input P W width × Bits n :=
  (((x.1.1.1, x.1.2), fun i ↦ strip (x.2 i)), x.1.1.2)

def above (root : Pair P) (x : Layers P width) (j : Fin h) : Pair P :=
  if hj : j.val + 1 < h then (x ⟨j.val + 1, hj⟩).1.1 else root

def send (a : Layer P r) (p : Pair P) : Version P :=
  (Public.mk (P := P) a.1.1.1 a.1.2).pack p.1
    (encrypt (P := P) (fun i ↦ P.share (a.1.2 i) a.1.1.2) p.2 a.2)

def versions (root : Pair P) (x : Layers P width) (j : Fin h) : Version P :=
  send (x j) (above root x j)

theorem frames_zero (fill : P.SK) (root : Pair P) (x : Blocks P width) :
    frames fill root x 0 = versions root (fun i ↦ strip (x i)) := by
  funext j
  have e : parent root x j = above root (fun i ↦ strip (x i)) j := by
    unfold parent above
    split <;> rfl
  rw [frames, ite_eq_right (Nat.not_lt_zero _), e]
  rfl

namespace Sources

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P W)

noncomputable def layer (r : Nat) : Measure (Layer P r) :=
  (S.pairs.prod (Measure.pi fun _ : Fin r ↦ S.pairs.map Prod.fst)).prod
    (Measure.pi fun _ : Fin r ↦ S.coins)

instance (r : Nat) : IsProbabilityMeasure (S.layer r) := by
  unfold layer
  infer_instance

noncomputable def inputs (width : Fin h → Nat) : Measure (Input P W width) :=
  (S.root.prod S.side).prod (Measure.pi fun i ↦ S.layer (width i))

instance (width : Fin h → Nat) : IsProbabilityMeasure (S.inputs width) := by
  unfold inputs
  infer_instance

theorem strip_preserving (r : Nat) : MeasurePreserving strip (S.block r) (S.layer r) := by
  have peers := measurePreserving_pi (fun _ : Fin r ↦ S.pairs)
    (fun _ ↦ S.pairs.map Prod.fst) (f := fun _ ↦ Prod.fst)
    (fun _ ↦ ⟨measurable_fst, rfl⟩)
  have coins : MeasurePreserving Prod.snd
      ((Measure.pi fun _ : Fin r ↦ S.keys).prod (Measure.pi fun _ : Fin r ↦ S.coins))
        (Measure.pi fun _ : Fin r ↦ S.coins) := measurePreserving_snd
  exact ((MeasurePreserving.id S.pairs).prod peers).prod coins

theorem exchange {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a : Measure A) (b : Measure B) (c : Measure C) [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun t : (A × B) × C ↦ ((t.1.1, t.2), t.1.2))
      ((a.prod b).prod c) ((a.prod c).prod b) :=
  ((measurePreserving_prodAssoc a c b).symm _).comp
    (((MeasurePreserving.id a).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc a b c))

theorem project_preserving (n : Nat) (width : Fin h → Nat) :
    MeasurePreserving project (S.samples n width) ((S.inputs width).prod (uniform n)) := by
  let l := Measure.pi fun i ↦ S.layer (width i)
  have paths : MeasurePreserving (fun x : Blocks P width ↦ fun i ↦ strip (x i))
      (S.blocks width) l :=
    measurePreserving_pi _ _ (f := fun _ ↦ strip) (fun i ↦ S.strip_preserving (width i))
  exact (exchange (S.root.prod S.side) (uniform n) l).comp
    ((exchange S.root (uniform n) S.side).prod paths)

end Sources
end Proofs.BeeKEM.Security.Batch.Path
