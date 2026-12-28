module

public import Proofs.BeeKEM.Security.OneJoint
public import Proofs.BeeKEM.Security.OneFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Root
open scoped ENNReal

variable {Ω : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (Ω z)]
    (D : ∀ z, Data (Ω z) (P z) (bits z)) (μ : ∀ z, Measure (Ω z))
    [∀ z, IsProbabilityMeasure (μ z)]

def protocol : PlanB.Protocol Unit Ω (fun z ↦ Ω z × SessionExample.Phase)
    (fun z ↦ Reply (P z)) P bits where
  controller z := (D z).controller
  law := μ
  prob _ := inferInstance

noncomputable def error (z : Nat) : ℝ≥0∞ := μ z {x | ¬ ((D z).trial x).ok}

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]

theorem correct (reliable : Negligible (error D μ)) (A : Players P bits) :
    ((protocol D μ).runs A).Correct (protocol D μ).experiment.law := by
  refine ⟨inferInstance, (protocol D μ).observable_runs A, _, reliable, ?_⟩
  intro z k _ b
  let bad := {x | ¬ ((D z).trial x).ok}
  let all : Set (Nat → Bits (bits z)) := Set.univ
  calc
    _ ≤ law (μ z) (uniform (bits z)) (bad ×ˢ all) := by
      apply measure_mono
      exact fun ω h ↦ ⟨fun ok ↦ h ((D z).final_correct (A z) k (fun _ ↦ b) ω ok), trivial⟩
    _ = _ := by simp [law, all, bad, error]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (p : Batch.Sources P (fun z ↦ Origin (P z)))
    (fill : ∀ z, (P z).SK) (A : Players P bits) (q : Nat → Nat)

def Sampled : Prop :=
  ∀ z, MeasurePreserving (D z).rootInput (μ z)
    (inputs (p.seed z) (p.pairs z) (p.encryption z) 1)

def program (z k : Nat) := (D z).rootProgram (fill z) (A z) (q z) k

omit [∀ z, MeasurableSpace (Ω z)] [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)] in
theorem legal (length : ∀ z x, p.length z x = p.length z (fill z)) (z k : Nat) (b : Bool) :
    let C := (program D fill A q z k).context b
    (C.nike true).count = 1 ∧ C.se.count = 1 ∧ C.se.EqualLength (p.length z) :=
  (program D fill A q z k).legal (p.length z) (length z) b

noncomputable abbrev experiment (n z : Nat) :=
  tapes (p.seed z) (p.pairs z) (p.symmetric z) (p.encryption z) n

noncomputable def hkGap (b : Bool) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (Hybrid.gap (Batch.hkr (experiment p (bits z) z))
    (((program D fill A q z k).context b).nike true))

noncomputable def seGap (b : Bool) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (Hybrid.gap (Batch.cpa (experiment p (bits z) z))
    ((program D fill A q z k).context b).se)

noncomputable def outputGap (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (Hybrid.gap (outputGame (p.seed z) (p.pairs z) (p.symmetric z)
    (p.encryption z) (D z).encode) (program D fill A q z k).test)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
  [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
  [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
  [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
  {D μ p fill A q}

theorem indistinguishable (sample : Sampled D μ p)
    (queries : ∀ z, Game.QueryBound (A z) (q z))
    (hkr : ∀ b, UniformSmall (hkGap D p fill A q b))
    (se : ∀ b, UniformSmall (seGap D p fill A q b))
    (output : UniformSmall (outputGap D p fill A q)) :
    (protocol D μ).experiment.Indistinguishable A := by
  have side (b : Bool) := (hkr b).add (se b)
  refine ⟨(protocol D μ).observable A, (((side true).add output).add (side false)).mono ?_⟩
  intro z k hk
  have h := (D z).joint_bound (fill z) (A z) (q z) k (p.symmetric z)
    ((queries z).budget _) hk (sample z)
  exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)) ENNReal.ofReal_add_le))

theorem main (sample : Sampled D μ p) (reliable : Negligible (error D μ))
    {efficient : Players P bits → Prop}
    (tests : ∀ A, efficient A → ∃ q, (∀ z, Game.QueryBound (A z) (q z)) ∧
      (∀ b, UniformSmall (hkGap D p fill A q b)) ∧
      (∀ b, UniformSmall (seGap D p fill A q b)) ∧ UniformSmall (outputGap D p fill A q)) :
    (protocol D μ).experiment.Secure efficient ∧
      ∀ A, ((protocol D μ).runs A).Correct (protocol D μ).experiment.law := by
  refine ⟨?_, correct D μ reliable⟩
  intro A ha
  obtain ⟨q, queries, h, e, out⟩ := tests A ha
  exact indistinguishable sample queries h e out

end Proofs.BeeKEM.Security.OneSession.Joint
