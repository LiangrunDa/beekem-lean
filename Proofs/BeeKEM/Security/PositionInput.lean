module

public import Proofs.BeeKEM.Security.PositionUniform

@[expose] public section

namespace Proofs.BeeKEM.Security.Position

open MeasureTheory SingleChallenge

abbrev Input (Ω K : Type) (q : Nat) := Nat × Ω × Prefix K q

abbrev Choice (K V : Type) := Option (K × (K → V))

variable {Ω K T V : Type} {q : Nat}

def select (D : Ω → ReadTree K T) (keep : T → V) (pad : K)
    (x : Input Ω K q) : Choice K V :=
  if x.1 < q then
    ((D x.2.1).probe x.1 (extend x.2.2 pad)).map (fun p ↦ (p.1, keep ∘ p.2))
  else none

theorem pad_eq (D : Ω → ReadTree K T) (keep : T → V) (x : Input Ω K q) (u v : K) :
    select D keep u x = select D keep v x := by
  by_cases lt : x.1 < q
  · have eq : ∀ i < x.1, extend x.2.2 u i = extend x.2.2 v i := by
      intro i hi
      simp [extend, hi.trans lt]
    simp only [select, ReadTree.probe_prefix _ eq]
  · simp [select, lt]

theorem trial_iff (D : Ω → ReadTree K T) {P : T → Prop} {keep : T → V} {F : V → Prop}
    (correct : ∀ t, F (keep t) ↔ P t) (pad : K) (b : Bool) (x : Input Ω K q) (y : K) :
    (x.1, x.2, y) ∈ trial D P q b ↔ observe F b y (select D keep pad x) := by
  rw [pad_eq D keep x pad y]
  by_cases lt : x.1 < q
  · simp only [trial, single, Set.mem_ofPred_eq, lt, true_and, select, ↓reduceIte]
    cases (D x.2.1).probe x.1 (extend x.2.2 y) with
    | none => rfl
    | some p => exact (correct _).symm
  · simp [trial, select, lt, observe]

variable [MeasurableSpace Ω] [MeasurableSpace K] (μ : Measure Ω) (ν : Measure K)
  [IsProbabilityMeasure ν]

noncomputable def inputs (q : Nat) : Measure (Input Ω K q) :=
  (draw q).prod (μ.prod (block ν q))

variable [IsProbabilityMeasure μ]

instance (q : Nat) : IsProbabilityMeasure (inputs μ ν q) := by
  unfold inputs
  infer_instance

theorem attach (q : Nat) :
    MeasurePreserving (fun z : Input Ω K q × K ↦ (z.1.1, z.1.2, z.2))
      ((inputs μ ν q).prod ν) ((draw q).prod (finiteLaw μ ν q)) :=
  measurePreserving_prodAssoc (draw q) (μ.prod (block ν q)) ν

end Proofs.BeeKEM.Security.Position
