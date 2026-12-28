module

public import Proofs.BeeKEM.Security.PhaseRepeatedSignal
public import Proofs.BeeKEM.Security.LiveBroadcastCommonLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

open MeasureTheory SingleChallenge Growing.RepeatedRecovery.Broadcast

variable {Ω : Type} [MeasurableSpace Ω]

theorem bit_at (μ : Measure Ω) (E : Set Ω) (j : Nat) (b : Bool) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ ω.2 j 0 = b} = μ.real E * (1 / 2) := by
  let s : Set (Bits (n+1)) := {y | y 0 = b}
  have meas : MeasurableSet s := (measurableSet_singleton b).preimage (measurable_pi_apply 0)
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ω.2 j 0 = b} =
      E ×ˢ Set.pi (↑({j} : Finset Nat)) (fun _ ↦ s) := by
    ext ω
    simp [s]
  rw [eq, measureReal_def, law_cylinder _ _ _ _ _ (fun _ _ ↦ meas), Finset.prod_singleton,
    ENNReal.toReal_mul]
  exact congrArg (μ.real E * ·) (Adaptive.bit_uniform (n := n) b)

theorem measurable_prefix (E : Set Ω) (he : MeasurableSet E) (N : Nat) (v : Nat → Bool) :
    MeasurableSet {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ∀ i < N, ω.2 i 0 = v i} := by
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ∀ i < N, ω.2 i 0 = v i} =
      (Prod.fst ⁻¹' E) ∩ ⋂ i : Fin N, {ω : Coins Ω (Bits (n+1)) | ω.2 i.val 0 = v i.val} := by
    ext ω
    simp [Fin.forall_iff]
  rw [eq]
  refine (he.preimage measurable_fst).inter (MeasurableSet.iInter fun i ↦ ?_)
  exact (measurableSet_singleton (v i)).preimage
    ((measurable_pi_apply 0).comp ((measurable_pi_apply i.val).comp measurable_snd))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem signal_joint (E : Set Ω) (he : MeasurableSet E) (N : Nat) (v : Nat → Bool) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ ∀ j < N, signal ω.2 j = v j} =
      μ.real E * (1 / 2)^N := by
  cases N with
  | zero =>
    simpa using CommonRound.first_bits (n := n) μ E 0 v
  | succ d =>
    let part (b : Bool) : Set (Coins Ω (Bits (n+1))) :=
      {ω | ω.1 ∈ E ∧ ∀ i < d+2, ω.2 i 0 = pattern v b i}
    have dis : Disjoint (part false) (part true) := by
      refine Set.disjoint_left.mpr fun ω l r ↦ ?_
      have no := (l.2 0 (by omega)).symm.trans (r.2 0 (by omega))
      contradiction
    have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ∀ j < d+1, signal ω.2 j = v j} =
        part false ∪ part true := by
      ext ω
      simp only [Set.mem_ofPred_eq,signal_prefix,Set.mem_union,part,Bool.exists_bool,and_or_left]
    rw [eq,measureReal_union dis (measurable_prefix E he _ _)]
    unfold part
    rw [CommonRound.first_bits,CommonRound.first_bits,pow_succ _ (d+1)]
    ring

theorem signal_law (N : Nat) (v : Nat → Bool) :
    (law μ (uniform (n+1))).real {ω | ∀ j < N, signal ω.2 j = v j} = (1 / 2)^N := by
  simpa using signal_joint (n := n) μ Set.univ MeasurableSet.univ N v

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
