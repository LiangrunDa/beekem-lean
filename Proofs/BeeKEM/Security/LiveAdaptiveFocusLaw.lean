module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocusResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω] {n : Nat}

theorem nth_bit (μ : Measure Ω) (E : Set Ω) (j : Nat) (bit : Bool) :
    (law μ (IdealSecret.uniform (n+1))).real {ω | ω.1 ∈ E ∧ ω.2 j 0 = bit} = μ.real E * (1 / 2) := by
  let s : Set (Bits (n+1)) := {y | y 0 = bit}
  have meas : MeasurableSet s := (measurableSet_singleton bit).preimage (measurable_pi_apply 0)
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ω.2 j 0 = bit} =
      E ×ˢ Set.pi (↑({j} : Finset Nat)) (fun _ ↦ s) := by
    ext ω
    simp [s]
  rw [eq, measureReal_def, law_cylinder _ _ _ _ _ (fun _ _ ↦ meas), Finset.prod_singleton,
    ENNReal.toReal_mul]
  exact congrArg (μ.real E * ·) (bit_uniform (n := n) bit)

variable [DecidableEq U] {a b : U} {xs : List U}
    (D : Data U Ω P (n+1)) (f : Transform Ω (n+1)) (k p r : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (j : Fin (a :: b :: xs).length)
    (ideal : w j.val = false) (pos : 0 < k) (le : k ≤ r)

def together (a b : U) (xs : List U) (p k : Nat) (tr : Transcript U) : Prop :=
  let us := a :: b :: xs
  let e := target p xs.length
  challengeCount tr.log = us.length ∧ ∀ l < us.length, Screen.Accept k (e+l-1) tr

include good ideal pos le

omit [MeasurableSpace Ω] in
theorem together_iff (ω : Coins Ω (Bits (n+1))) :
    together a b xs p k ((D.derived f).game.run
      (contest a b xs p r watch j.val (fun z ↦ z 0)) k w ω) ↔ ω.2 j.val 0 = true := by
  obtain ⟨_, count, score⟩ := contest_ideal k ω.2 w p r watch good j (fun z ↦ z 0) D f ω.1 ideal
  exact ⟨fun h ↦ ((score _ j.isLt).mp (h.2 _ j.isLt)).2.2,
    fun answer ↦ ⟨count, fun l lt ↦ (score l lt).mpr ⟨pos, le, answer⟩⟩⟩

theorem contest_joint (μ : Measure Ω) (E : Set Ω) :
    (law μ (IdealSecret.uniform (n+1))).real {ω | ω.1 ∈ E ∧ together a b xs p k ((D.derived f).game.run
      (contest a b xs p r watch j.val (fun z ↦ z 0)) k w ω)} = μ.real E * (1 / 2) := by
  simp only [together_iff D f k p r watch good w j ideal pos le]
  exact nth_bit μ E _ _

theorem contest_half (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (law μ (IdealSecret.uniform (n+1))).real {ω | together a b xs p k ((D.derived f).game.run
      (contest a b xs p r watch j.val (fun z ↦ z 0)) k w ω)} = 1 / 2 := by
  simpa using contest_joint D f k p r watch good w j ideal pos le μ Set.univ

theorem original_half (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (law μ (IdealSecret.uniform (n+1))).real {ω | together a b xs p k (D.controller.source.game.run
      (contest a b xs p r watch j.val (fun z ↦ z 0)) k w ω)} = 1 / 2 := by
  rw [← D.original]
  exact contest_half D Data.unchanged k p r watch good w j ideal pos le μ

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
