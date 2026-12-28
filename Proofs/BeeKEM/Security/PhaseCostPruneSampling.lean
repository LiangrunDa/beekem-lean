module

public import Proofs.BeeKEM.Security.PhaseCostLearningFair
public import Proofs.BeeKEM.Security.PhaseCostPruneAverageSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret MeasureTheory Batch.Path
open Learning.Meter (Primitive Fair FairSources)
open Cost (Tick)

variable {P : Nat → Suite} {widths : Nat → Nat}

structure Setup (P : Nat → Suite) (bits : Nat → Nat) where
  K : ∀ z, Keys (P z)
  pairs : ∀ z, Fair (Batch.Pair (P z))
  coins : ∀ z, Fair (P z).Coins
  pointwise : ∀ z u, (K z).sk ((pairs z).run u).value.1 = ((pairs z).run u).value.2
  e : ∀ z, (P z).SK ↪ Bits (bits z)
  decode : ∀ z, Bits (bits z) → (P z).SK
  parse : ∀ z, Function.LeftInverse (decode z) (e z)
  key : ∀ z, (P z).DK ≃ Bits (bits z)
  inverseSteps : ∀ z, Bits (bits z) → Nat

namespace Setup

variable (A : Setup P widths)

def enc (z : Nat) : (P z).DK → Bits (widths z) := A.key z

def keys (z : Nat) : Fair (P z).DK :=
  ⟨widths z,fun v ↦ ⟨(A.key z).symm v,A.inverseSteps z v⟩⟩

def fill (z : Nat) : (P z).SK := ((A.pairs z).run (fun _ ↦ false)).value.2

def pad (z : Nat) : Bits (widths z) := A.e z (A.fill z)

theorem decode_pad (z : Nat) : A.decode z (A.pad z) = A.fill z := A.parse z _

def localSources : FairSources P := ⟨A.pairs,A.keys,A.coins⟩

def T : Primitive P := A.localSources.primitive

structure Fast : Prop where
  pairs : Fair.Fast A.pairs
  coins : Fair.Fast A.coins
  keys : Fair.Fast A.keys

theorem Fast.bits {A : Setup P widths} (ok : A.Fast) : PolyBound widths := ok.keys.length

theorem fast (ok : A.Fast) : A.T.Fast := A.localSources.fast ok.pairs ok.keys ok.coins

theorem fast_of (pb : PolyBound widths) (pairs : Fair.Fast A.pairs) (coins : Fair.Fast A.coins)
    {p : Nat → Nat} (pp : PolyBound p) (fee : ∀ z v, A.inverseSteps z v ≤ p z) :
    A.Fast := ⟨pairs,coins,pb,p,pp,fee⟩

section

variable {α : Type} [MeasurableSpace α]

noncomputable def distribution (F : Fair α) : Measure α :=
  (uniform F.length).map fun u ↦ (F.run u).value

instance (F : Fair α) : IsProbabilityMeasure (distribution F) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

theorem exact_distribution (F : Fair α) : F.Law (distribution F) := ⟨measurable_of_finite _,rfl⟩

theorem support [MeasurableSingletonClass α] (F : Fair α) :
    ∀ᵐ y ∂distribution F, ∃ x, (F.run x).value = y :=
  ae_map_mem_range (Set.countable_range _).measurableSet (measurable_of_finite _).aemeasurable

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def S (z : Nat) : Sources (P z) Unit where
  root := ((distribution (A.pairs z)).map Prod.fst).prod (distribution (A.pairs z))
  side := Measure.dirac ()
  pairs := distribution (A.pairs z)
  keys := distribution (A.keys z)
  coins := distribution (A.coins z)
  root_prob := by
    have : IsProbabilityMeasure ((distribution (A.pairs z)).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    infer_instance
  side_prob := inferInstance
  pairs_prob := inferInstance
  keys_prob := inferInstance
  coins_prob := inferInstance

theorem independent (z : Nat) :
    (A.S z).root = ((A.S z).pairs.map Prod.fst).prod (A.S z).pairs := rfl

theorem law : A.T.Law A.S :=
  A.localSources.law (fun _ ↦ exact_distribution _) (fun _ ↦ exact_distribution _)
    (fun _ ↦ exact_distribution _)

theorem consistent [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] : Dual.Consistent A.K A.S := by
  intro z
  have valid : ∀ᵐ y ∂(A.S z).pairs, (A.K z).sk y.1 = y.2 := by
    refine (support (A.pairs z)).mono ?_
    rintro _ ⟨u,rfl⟩
    exact A.pointwise z u
  have : IsProbabilityMeasure ((A.S z).pairs.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have proj : MeasurePreserving Prod.snd (A.S z).root (A.S z).pairs := by
    rw [A.independent]
    exact measurePreserving_snd
  exact ⟨proj.quasiMeasurePreserving.ae valid,valid⟩

theorem uniformKey [∀ z, MeasurableSingletonClass (P z).DK] (z : Nat) :
    MeasurePreserving (A.enc z) (A.S z).keys (uniform (widths z)) := by
  have : Finite (P z).DK := Finite.of_equiv _ (A.key z).symm
  have measurable : Measurable (A.enc z) := measurable_of_finite _
  refine ⟨measurable,?_⟩
  change ((uniform (widths z)).map (A.key z).symm).map (A.enc z) = _
  rw [Measure.map_map measurable (measurable_of_finite _)]
  exact (congrArg (Measure.map · (uniform (widths z)))
    (show A.enc z ∘ (A.key z).symm = id from funext (A.key z).apply_symm_apply)).trans Measure.map_id

end Setup

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
