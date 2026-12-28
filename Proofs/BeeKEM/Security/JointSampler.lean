module

public import Proofs.BeeKEM.Security.JointFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession.Joint

open MeasureTheory IdealSecret Batch.Root

abbrev Draw (P : Suite) := Input P 1

variable {P : Suite} {n : Nat} (K : Keys P) (encode : P.SK ↪ Bits n)

def generate : Data (Draw P) P n where
  initial x := x.1.1
  keys _ := K
  tape x :=
    { key := fun j ↦ if j = 0 then x.2.1.1.1 else x.1.2.1
      dummy := fun _ ↦ x.2.1.2 0
      coins := fun _ _ ↦ x.2.2 0 }
  encode := encode

theorem generated_input (x : Draw P) (root : K.sk x.1.2.1 = x.1.2.2)
    (leaf : K.sk x.2.1.1.1 = x.2.1.1.2) :
    (generate K encode).rootInput x = x := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl root))
    (Prod.ext (Prod.ext (Prod.ext rfl leaf) ?_) ?_)
  · funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  · funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl

theorem generated_trial (x : Draw P) (root : K.sk x.1.2.1 = x.1.2.2)
    (leaf : K.sk x.2.1.1.1 = x.2.1.1.2) :
    (generate K encode).trial x =
      ⟨P.share (x.2.1.2 0) x.2.1.1.2, x.1.2.2, x.2.2 0⟩ := by
  rw [← root, ← leaf]
  rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins] {ρ : Measure (Origin P)} {kg : Measure (Batch.Pair P)}
    (enc : Measure P.Coins) [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg]
    [IsProbabilityMeasure enc]

instance input_probability : IsProbabilityMeasure (inputs ρ kg enc 1) := by
  unfold inputs
  infer_instance

theorem sampled (root : ∀ᵐ p ∂ρ, K.sk p.2.1 = p.2.2)
    (leaf : ∀ᵐ p ∂kg, K.sk p.1 = p.2) :
    MeasurePreserving (generate K encode).rootInput (inputs ρ kg enc 1)
      (inputs ρ kg enc 1) := by
  let peers := Measure.pi fun _ : Fin 1 ↦ kg.map Prod.fst
  let coins := Measure.pi fun _ : Fin 1 ↦ enc
  have left : MeasurePreserving Prod.fst (inputs ρ kg enc 1) ρ := measurePreserving_fst
  have right : MeasurePreserving Prod.snd (inputs ρ kg enc 1) ((kg.prod peers).prod coins) :=
    measurePreserving_snd
  have block : MeasurePreserving Prod.fst ((kg.prod peers).prod coins) (kg.prod peers) :=
    measurePreserving_fst
  have focus : MeasurePreserving Prod.fst (kg.prod peers) kg := measurePreserving_fst
  have hr := left.quasiMeasurePreserving.ae root
  have hl := (focus.comp (block.comp right)).quasiMeasurePreserving.ae leaf
  have eq : (generate K encode).rootInput =ᵐ[inputs ρ kg enc 1] id :=
    (hr.and hl).mono (fun x h ↦ generated_input K encode x h.1 h.2)
  exact ⟨measurable_of_countable _, (Measure.map_congr eq).trans Measure.map_id⟩

theorem sampled_iid (valid : ∀ᵐ p ∂kg, K.sk p.1 = p.2) :
    let ν := inputs ((kg.map Prod.fst).prod kg) kg enc 1
    MeasurePreserving (generate K encode).rootInput ν ν := by
  have snd : MeasurePreserving Prod.snd ((kg.map Prod.fst).prod kg) kg := measurePreserving_snd
  exact sampled K encode enc (snd.quasiMeasurePreserving.ae valid) valid

end Proofs.BeeKEM.Security.OneSession.Joint
