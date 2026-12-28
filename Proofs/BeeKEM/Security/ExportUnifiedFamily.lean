module

public import Proofs.BeeKEM.Security.ExportUnified

@[expose] public section

namespace Proofs.BeeKEM.Security.Export.Unified

open MeasureTheory Batch.Path IdealSecret Averaging Finset
open _root_.Proofs.BeeKEM.Security.Batch
open scoped ENNReal

section Observer

variable {P : Suite} {W : Type} {n h N Q : Nat}
    (F : Linear.Roots P W n h N Q) (enc : P.DK → Bits n)

def observer : Sampler (HKR P (Pool.Private P W n h N)) where
  challenges := Q
  layers := 1
  active _ := 1
  table j := if lt : j < Q then
    let call := Slot.run (test (F ⟨j, lt⟩) enc) false
    ⟨fun _ ↦ call, fun _ ↦ call⟩
  else Batch.idle

theorem allows : (observer F enc).Allows (fun B ↦ B.count ≤ N+1) := by
  intro j lt l _
  change j < Q at lt
  simp only [observer, dite_eq_left lt]
  apply Row.allows
  · exact fun _ _ ↦ le_rfl
  · exact fun _ _ ↦ le_rfl

theorem observer_average (H : HKR P (Pool.Private P W n h N) → Bool → ℝ) (b : Bool) :
    (observer F enc).prob H b = Wave.average (fun i ↦ H (test (F i) enc)) b := by
  unfold Sampler.prob Averaging.uniform
  change (∑ j ∈ range Q, ∑ l ∈ range (2*1), prob H (((observer F enc).table j).slot 1 1 l) b) /
    (2 * (Q : ℝ) * ((1 : Nat) : ℝ)) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp [observer, Row.slot, sum_range_succ, prob, Hybrid.output, Wave.average,
    sum_add_distrib, div_eq_mul_inv]
  ring

end Observer

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}
    (D : Linear.Plans P W n h N Q) (F : Linear.Finals P W n h N Q)

def terminal (enc : ∀ z, (P z).DK → Bits (n z)) : NikePrograms P (Wave.Random P W n h N) :=
  fun z k ↦ observer (F z k) (enc z)

theorem admissible (enc : ∀ z, (P z).DK → Bits (n z)) (pn : PolyBound N) :
    HKR.Admissible (terminal F enc) :=
  ⟨fun z ↦ N z+1, pn.add (PolyBound.const 1), fun z k _ ↦ allows (F z k) (enc z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))
    (enc : ∀ z, (P z).DK → Bits (n z))
    [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]
    {fastH : NikePrograms P (Wave.Random P W n h N) → Prop}
    {fastE : SePrograms P (Wave.Random P W n h N) → Prop}
    {len : ∀ z, (P z).SK → Nat}

theorem terminal_prob (z k : Nat)
    (root : (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (law : MeasurePreserving (enc z) (S z).keys (IdealSecret.uniform (n z))) (b : Bool) :
    (terminal F enc z k).prob (hkr (Pool.tapes (S z) (n z) (h z) (N z))) b =
      testOut (F z k) (S z) (enc z) b := by
  rw [terminal, observer_average, testOut]
  exact congrArg (fun p ↦ Wave.average p b) (funext fun i ↦
    funext (test_prob (F z k i) (enc z) (S z) root law))

theorem terminal_gap (len : ∀ z, (P z).SK → Nat) (z k : Nat)
    (root : (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (law : MeasurePreserving (enc z) (S z).keys (IdealSecret.uniform (n z))) :
    (terminal F enc z k).gap ((Wave.batch S n h N len).nikeGame z) =
      |diff (testOut (F z k) (S z) (enc z))| := by
  let H := hkr (Pool.tapes (S z) (n z) (h z) (N z))
  change |(terminal F enc z k).prob H true - (terminal F enc z k).prob H false| = _
  rw [terminal_prob _ _ _ _ _ root law, terminal_prob _ _ _ _ _ root law]
  rfl

theorem of_secure (pn : PolyBound N) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (law : ∀ z, MeasurePreserving (enc z) (S z).keys (IdealSecret.uniform (n z)))
    (hk : Averaging.Secure (Wave.batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (se : Averaging.Secure (Wave.batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (allowedH : fastH (Linear.left D)) (allowedE : fastE (Linear.right D))
    (allowedO : fastH (terminal F enc)) : Small D F S enc := by
  obtain ⟨legalH, legalE⟩ := Linear.admissible D len pn fixed
  refine ⟨root, law, (hk _ ⟨allowedH, legalH⟩).mono ?_,
    (se _ ⟨allowedE, legalE⟩).mono ?_, (hk _ ⟨allowedO, admissible F enc pn⟩).mono ?_⟩
  · intro z k _
    rw [Linear.left_gap]
  · intro z k _
    rw [Linear.right_gap]
  · intro z k _
    rw [terminal_gap F S enc len z k (root z) (law z)]

end Proofs.BeeKEM.Security.Export.Unified
