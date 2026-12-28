module

public import Proofs.BeeKEM.Security.RootView

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Root

open MeasureTheory IdealSecret

variable {P : Suite} {n r : Nat}

abbrev Input (P : Suite) (r : Nat) :=
  Origin P × (Pair P × (Fin r → P.PK)) × (Fin r → P.Coins)

def project (t : Tape P (Seed P n) r) : Input P r × Bits n :=
  ((t.1.1, (t.2.1.1, fun i ↦ (t.2.1.2 i).1), t.2.2.2), t.1.2)

def broadcast (s : Input P r) : Version P :=
  (Public.mk (P := P) s.2.1.1.1 s.2.1.2).pack s.1.2.1
    (encrypt (P := P) (fun i ↦ P.share (s.2.1.2 i) s.2.1.1.2) s.1.2.2 s.2.2)

def Delivery.event (D : Delivery P n) (b : Bool) : Set (Input P D.count × Bits n) :=
  {x | D.observe x.1.1.1 (broadcast x.1) (candidate D.encode b (x.1.1, x.2)) = true}

theorem Delivery.project_event (D : Delivery P n) (b : Bool) :
    project ⁻¹' D.event b = {t | (D.context b).accept true true t = true} := rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (ρ : Measure (Origin P)) (kg : Measure (Pair P))
    (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable def inputs (r : Nat) : Measure (Input P r) :=
  ρ.prod ((kg.prod (Measure.pi fun _ : Fin r ↦ kg.map Prod.fst)).prod
    (Measure.pi fun _ : Fin r ↦ enc))

noncomputable abbrev tapes (n : Nat) :=
  Batch.law (P := P) (ρ.prod (uniform n)) kg dk enc

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg]
    [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]

theorem project_preserving (n r : Nat) :
    MeasurePreserving project (tapes ρ kg dk enc n r) ((inputs ρ kg enc r).prod (uniform n)) := by
  let peers := Measure.pi fun _ : Fin r ↦ kg.map Prod.fst
  let encryption := Measure.pi fun _ : Fin r ↦ enc
  let a := (kg.prod peers).prod encryption
  have peer : MeasurePreserving (fun f : Fin r → Pair P ↦ fun i ↦ (f i).1)
      (Measure.pi fun _ : Fin r ↦ kg) peers :=
    measurePreserving_pi _ _ (f := fun _ ↦ Prod.fst) (fun _ ↦ ⟨measurable_fst, rfl⟩)
  have coins : MeasurePreserving Prod.snd
      ((Measure.pi fun _ : Fin r ↦ dk).prod encryption) encryption := measurePreserving_snd
  have strip := (MeasurePreserving.id (ρ.prod (uniform n))).prod
    (((MeasurePreserving.id kg).prod peer).prod coins)
  exact ((measurePreserving_prodAssoc ρ a (uniform n)).symm _).comp
    (((MeasurePreserving.id ρ).prod Measure.measurePreserving_swap).comp
      ((measurePreserving_prodAssoc ρ (uniform n) a).comp strip))

variable [Countable P.PK] [Countable P.SK] [Countable P.Coins]
  [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
  [MeasurableSingletonClass P.Coins]

theorem Delivery.probability (D : Delivery P n) (b : Bool) :
    ((inputs ρ kg enc D.count).prod (uniform n)).real (D.event b) =
      outcome (tapes ρ kg dk enc n) (D.context b) true true := by
  rw [← (project_preserving ρ kg dk enc n D.count).measureReal_preimage
    (Set.to_countable (D.event b)).measurableSet.nullMeasurableSet, D.project_event]
  rfl

end Proofs.BeeKEM.Security.Batch.Root
