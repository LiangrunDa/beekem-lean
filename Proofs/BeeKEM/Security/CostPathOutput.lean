module

public import Proofs.BeeKEM.Security.CostPathLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Path

open MeasureTheory
open _root_.Proofs.BeeKEM.Security.Batch Batch.Path IdealSecret

variable {P : Suite} {W : Type} {h n r R p : Nat} {width : Fin h → Nat}
  {D : Delivery P W n h}

abbrev Extras (P : Suite) {h : Nat} (width : Fin h → Nat) :=
  ∀ i, Root.Extras P (width i)

abbrev Output (P : Suite) (W : Type) (n : Nat) {h : Nat} (width : Fin h → Nat) :=
  (Root.Output P n × W) × Extras P width

def exposeBlock (a : Block P r) : Root.Extras P r :=
  ((a.1.1.1, fun i ↦ (a.1.2 i).1), a.2)

def expose (a : Delivery.Out P W n width) : Output P W n width :=
  (a.1, fun j ↦ exposeBlock (a.2 j))

def upper (root : P.PK) (x : Extras P width) (i : Fin h) : P.PK :=
  if hi : i.val + 1 < h then (x ⟨i.val + 1, hi⟩).1.1 else root

theorem upper_expose (root : P.PK) (fill : P.SK) (x : Blocks P width) (i : Fin h) :
    upper root (fun j ↦ exposeBlock (x j)) i = (parent (root, fill) x i).1 := by
  unfold upper parent
  split <;> rfl

def encryptOne (a : Root.Extras P r) (pk : P.PK) (fill : P.SK) : Tick (Version P) :=
  let pub : Public P r := ⟨a.1.1, a.1.2⟩
  assemble pub pk (fun i ↦ ⟨P.enc (a.2.1 i) fill (a.2.2 i), 5⟩)

theorem seal_expose (a : Block P r) (pk : P.PK) (fill : P.SK) :
    (encryptOne (exposeBlock a) pk fill).value = frame a pk fill false := by
  rw [encryptOne]
  dsimp only
  rw [assemble_value]
  rfl

def seals (root : P.PK) (fill : P.SK) (x : Extras P width) : Tick (Fin h → Version P) :=
  table fun i ↦
    let layer := encryptOne (x i) (upper root x i) fill
    ⟨layer.value, layer.steps + 6⟩

theorem seals_expose (root : P.PK) (fill : P.SK) (x : Blocks P width) :
    (seals root fill (fun j ↦ exposeBlock (x j))).value =
      frames fill (root, fill) x h := by
  rw [seals, table_value]
  funext i
  simp only [frames, upper_expose root fill x i, seal_expose, ite_eq_left i.isLt]

theorem seals_steps (root : P.PK) (fill : P.SK) (x : Extras P width)
    (limit : ∀ j, width j ≤ R) : (seals root fill x).steps ≤ arrayBound h R := by
  apply table_steps (p := R * 10 + 11)
  intro j
  apply Nat.add_le_add _ (show 6 ≤ 8 from by decide)
  exact (assemble_steps (u := 6) (fun _ ↦ show 5 ≤ 6 from by decide)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right 10 (limit j)) 3)

def output (V : Viewer D) (x : Output P W n width) : Tick Bool :=
  let array := seals x.1.1.2.1 D.fill x.2
  let out := V.run x.1.2 x.1.1.1 x.1.1.2.1 array.value x.1.1.2.2
  ⟨out.value, array.steps + out.steps + 3 * draws width + 5⟩

theorem output_expose (V : Viewer D) (x : Delivery.Out P W n width) :
    (output V (expose x)).value = D.finalView width x := by
  simp only [output, expose, V.correct, seals_expose]
  rfl

theorem output_steps {V : Viewer D} (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (x : Output P W n width) : (output V x).steps ≤ runBound h R p := by
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (seals_steps _ _ _ limit) (budget _ _ _ _ _))
    (Nat.mul_le_mul_left 3 (draws_le limit))) 5)
  unfold runBound programBound common
  omega

section Law

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Batch.Path.Sources P W)

noncomputable def publicLaw (D : Delivery P W n h) (width : Fin h → Nat) (b : Bool) :
    Measure (Output P W n width) :=
  ((Root.outputLaw S.root D.encode b).prod S.side).prod
    (Measure.pi fun i ↦ Root.extras S.pairs S.keys S.coins (width i))

theorem expose_preserving (D : Delivery P W n h) (width : Fin h → Nat) (b : Bool) :
    MeasurePreserving expose
      (((Root.outputLaw S.root D.encode b).prod S.side).prod (S.blocks width))
      (publicLaw S D width b) := by
  have pk : MeasurePreserving Prod.fst S.pairs (S.pairs.map Prod.fst) :=
    ⟨measurable_fst, rfl⟩
  have block (r : Nat) : MeasurePreserving exposeBlock (S.block r)
      (Root.extras S.pairs S.keys S.coins r) := by
    have peers := measurePreserving_pi (fun _ : Fin r ↦ S.pairs) (fun _ ↦ S.pairs.map Prod.fst)
      (f := fun _ ↦ Prod.fst) (fun _ ↦ pk)
    exact (pk.prod peers).prod (MeasurePreserving.id _)
  have extra (i : Fin h) : IsProbabilityMeasure
      (Root.extras S.pairs S.keys S.coins (width i)) := by
    unfold Root.extras
    infer_instance
  have root : IsFiniteMeasure (Root.outputLaw S.root D.encode b) := by
    unfold Root.outputLaw
    infer_instance
  exact (MeasurePreserving.id _).prod
    (measurePreserving_pi (fun i ↦ S.block (width i)) _ (f := fun _ ↦ exposeBlock)
      (fun i ↦ block (width i)))

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem output_law (V : Viewer D) (width : Fin h → Nat) (b : Bool) :
    (publicLaw S D width b).real {x | (output V x).value = true} = D.output width S b := by
  let E := {x : Output P W n width | (output V x).value = true}
  rw [← (expose_preserving S D width b).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet]
  unfold Delivery.output
  apply congrArg (Measure.real _)
  ext x
  exact iff_of_eq (congrArg (· = true) (output_expose V x))

end Law

end Proofs.BeeKEM.Security.Cost.Path
