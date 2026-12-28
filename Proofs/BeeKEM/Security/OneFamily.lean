module

public import Proofs.BeeKEM.Security.OneBound
public import Proofs.BeeKEM.Security.PlanB

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

abbrev Players (P : Nat → Suite) (bits : Nat → Nat) :=
  ∀ z, Player (P z) (bits z)

structure Series (Ω : Nat → Type) (P : Nat → Suite) (bits : Nat → Nat)
    [∀ z, MeasurableSpace (Ω z)] where
  data : ∀ z, Data (Ω z) (P z) (bits z)
  codec : ∀ z, Codec (P z) (bits z)
  law : ∀ z, Measure (Ω z)
  prob : ∀ z, IsProbabilityMeasure (law z)

namespace Series

attribute [instance] prob

variable {Ω : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
  [∀ z, MeasurableSpace (Ω z)] (T : Series Ω P bits)

def protocol : PlanB.Protocol Unit Ω (fun z ↦ Ω z × SessionExample.Phase)
    (fun z ↦ Reply (P z)) P bits where
  controller z := (T.data z).controller
  law := T.law
  prob := T.prob

abbrev trialError (z : Nat) : ℝ≥0∞ := T.law z {x | ¬ ((T.data z).trial x).ok}

theorem failure_le (A : Players P bits) (z k : Nat) (b : Bool) :
    (T.protocol.runs A).failure T.protocol.experiment.law z k b ≤ T.trialError z := by
  let bad := {x | ¬ ((T.data z).trial x).ok}
  let all : Set (Nat → Bits (bits z)) := Set.univ
  calc
    _ ≤ SingleChallenge.law (T.law z) (uniform (bits z)) (bad ×ˢ all) := by
      apply measure_mono
      exact fun ω h ↦ ⟨fun ok ↦ h ((T.data z).final_correct (A z) k (fun _ ↦ b) ω ok), trivial⟩
    _ = _ := by simp [SingleChallenge.law, all, bad, trialError]

def program (A : Players P bits) (q : Nat → Nat) (z k : Nat) :=
  ((T.codec z).program (A z) (q z) k).context

theorem legal (A : Players P bits) (q : Nat → Nat) (z k : Nat) :
    (∀ b, ((T.program A q z k).nike b).count = 1) ∧
      (T.program A q z k).se.count = 1 ∧
      (T.program A q z k).se.EqualLength (T.codec z).length :=
  ⟨fun _ ↦ rfl, rfl, ((((T.codec z).program (A z) (q z) k).legal).1 0 le_rfl).2⟩

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]

theorem correct (small : Negligible T.trialError) (A : Players P bits) :
    (T.protocol.runs A).Correct T.protocol.experiment.law :=
  ⟨inferInstance, T.protocol.observable_runs A, _, small, fun z k _ b ↦ T.failure_le A z k b⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

abbrev Sources (P : Nat → Suite) [∀ z, MeasurableSpace (P z).PK]
    [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] :=
  Batch.Sources P (fun z ↦ PublicKeys (P z))

variable (p : Sources P)

noncomputable def raw (z : Nat) : Measure (Raw (P z) (bits z)) :=
  Batch.law (P := P z) ((uniform (bits z)).prod (p.seed z))
    (p.pairs z) (p.symmetric z) (p.encryption z) 1

noncomputable def tapes (z : Nat) :=
  Batch.Payload.tapes (P z) (bits z) (p.seed z) (p.pairs z) (p.symmetric z) (p.encryption z)

structure Pairing (T : Series Ω P bits) (p : Sources P) where
  joint : ∀ z, Measure (Ω z × Raw (P z) (bits z))
  prob : ∀ z, IsProbabilityMeasure (joint z)
  left : ∀ z, MeasurePreserving Prod.fst (joint z) (T.law z)
  right : ∀ z, MeasurePreserving Prod.snd (joint z) (raw (bits := bits) p z)

attribute [instance] Pairing.prob

variable {T p}

noncomputable def Pairing.error (pair : T.Pairing p) (z : Nat) : ℝ≥0∞ :=
  pair.joint z {x | ¬ (T.data z).Agrees (T.codec z) x.1 x.2}

variable (T p)

noncomputable def nike (A : Players P bits) (q : Nat → Nat) (b : Bool) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (Hybrid.gap (Batch.hkr (tapes (bits := bits) p z)) ((T.program A q z k).nike b))

noncomputable def se (A : Players P bits) (q : Nat → Nat) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (Hybrid.gap (Batch.cpa (tapes (bits := bits) p z)) (T.program A q z k).se)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
  [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
  [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
  [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
  {T p} {A : Players P bits} {q : Nat → Nat}

theorem Pairing.bound (pair : T.Pairing p)
    (queries : ∀ z, Game.QueryBound (A z) (q z)) (z k : Nat) (hk : 1 ≤ k) :
    T.protocol.experiment.gap A z k ≤
      T.nike p A q true z k + T.se p A q z k + T.nike p A q false z k +
        (pair.error z + pair.error z) := by
  let bad := {x : Ω z × Raw (P z) (bits z) | ¬ (T.data z).Agrees (T.codec z) x.1 x.2}
  have h := (T.data z).bound (T.codec z) (bad := bad)
    ((queries z).budget (T.data z).controller.source.game) hk (pair.left z) (pair.right z)
    (ae_of_all _ fun _ h ↦ of_not_not h)
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [two_mul]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le)))

theorem Pairing.indistinguishable (pair : T.Pairing p) (small : Negligible pair.error)
    (queries : ∀ z, Game.QueryBound (A z) (q z))
    (left : ∀ b, UniformSmall (T.nike p A q b)) (right : UniformSmall (T.se p A q)) :
    T.protocol.experiment.Indistinguishable A := by
  have e : UniformSmall (fun z _ ↦ pair.error z) := ⟨_, small, fun _ _ _ ↦ le_rfl⟩
  exact ⟨T.protocol.observable A,
    ((((left true).add right).add (left false)).add (e.add e)).mono (pair.bound queries)⟩

theorem main (pair : T.Pairing p) (small : Negligible pair.error)
    (reliable : Negligible T.trialError)
    {efficient : Players P bits → Prop}
    (primitives : ∀ A, efficient A → ∃ q, (∀ z, Game.QueryBound (A z) (q z)) ∧
      (∀ b, UniformSmall (T.nike p A q b)) ∧ UniformSmall (T.se p A q)) :
    T.protocol.experiment.Secure efficient ∧
      ∀ A, (T.protocol.runs A).Correct T.protocol.experiment.law := by
  refine ⟨?_, T.correct reliable⟩
  intro A ha
  obtain ⟨q, queries, nike, se⟩ := primitives A ha
  exact pair.indistinguishable small queries nike se

end Series
end Proofs.BeeKEM.Security.OneSession
