module

public import Proofs.BeeKEM.Security.LiveAdaptiveFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open MeasureTheory SingleChallenge

variable {n : Nat} {Ω : Type} [MeasurableSpace Ω]

theorem bit_uniform (bit : Bool) :
    (uniform (n+1)).real {y | y 0 = bit} = 1 / 2 := by
  let put : Bits n ↪ Bits (n+1) :=
    ⟨Fin.cons (α := fun _ ↦ Bool) bit, Function.LeftInverse.injective
      (g := Fin.tail (α := fun _ ↦ Bool)) (fun y ↦ Fin.tail_cons (α := fun _ ↦ Bool) bit y)⟩
  have set : {y : Bits (n+1) | y 0 = bit} = ↑(Finset.univ.map put) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro ok
      refine ⟨Fin.tail y, ?_⟩
      change Fin.cons (α := fun _ ↦ Bool) bit (Fin.tail y) = y
      rw [← ok, Fin.cons_self_tail]
    · rintro ⟨z, rfl⟩
      exact Fin.cons_zero (α := fun _ ↦ Bool) bit z
  rw [set, measureReal_def, ← sum_measure_singleton]
  simp only [uniform_singleton, Finset.sum_const, Finset.card_map, Finset.card_univ,
    IdealSecret.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  rw [pow_succ]
  field_simp

theorem bit_law (μ : Measure Ω) (E : Set Ω) (bit : Bool) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ ω.2 0 0 = bit} = μ.real E * (1 / 2) := by
  let s : Set (Bits (n+1)) := {y | y 0 = bit}
  have meas : MeasurableSet s := (measurableSet_singleton bit).preimage (measurable_pi_apply 0)
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ω.2 0 0 = bit} =
      E ×ˢ Set.pi (↑({0} : Finset Nat)) (fun _ ↦ s) := by
    ext ω
    simp [s]
  rw [eq, measureReal_def, law_cylinder _ _ _ _ _ (fun _ _ ↦ meas), Finset.prod_singleton,
    ENNReal.toReal_mul]
  exact congrArg (μ.real E * ·) (bit_uniform (n := n) bit)

variable {a b : U} {xs : List U} {k p : Nat} {watch : Watch}

theorem Mark.unique {r s : Bool} {tr : Transcript U}
    (left : Mark a b xs k p watch r tr) (right : Mark a b xs k p watch s tr) : r = s := by
  obtain ⟨_, first⟩ := left.next
  obtain ⟨_, later⟩ := right.next
  have eq := List.append_cancel_left (first.symm.trans later)
  cases r <;> cases s <;> simp_all only [firstLog, second, List.cons_append,
    List.nil_append, List.cons.injEq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, true_and, false_and]

variable [DecidableEq U] (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (k p : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup)
    (w : Nat → Bool) (first : w 0 = false) (pos : 0 < k)

def bitPlayer (n k p : Nat) (a b : U) (xs : List U) (watch : Watch) :
    Game.Player U (Response U P (n+1)) :=
  player a b xs p watch
    (following a (fun _ _ value ↦ value 0) (fun _ ↦ Fin.last k) (fun _ ↦ true))

def branchSet (a b : U) (xs : List U) (bit : Bool) : Set (Coins Ω (Bits (n+1))) :=
  {ω | Mark a b xs k p watch bit
    ((D.derived f).game.run (bitPlayer n k p a b xs watch) k w ω)}

include good first pos

omit [MeasurableSpace Ω] in
theorem branchSet_eq (bit : Bool) :
    branchSet D f k p watch w a b xs bit = {ω | ω.2 0 0 = bit} := by
  ext ω
  obtain ⟨tree, _, actual⟩ := marked D f k p watch good w ω.1 ω.2
    (fun _ _ value ↦ value 0) (fun _ ↦ Fin.last k) pos (fun _ ↦ le_rfl)
  simp only [returned, first, Bool.false_eq_true, ↓reduceIte] at actual
  exact ⟨actual.unique, fun h ↦ h ▸ actual⟩

theorem measurable_branch (bit : Bool) :
    MeasurableSet (branchSet D f k p watch w a b xs bit) := by
  rw [branchSet_eq D f k p watch good w first pos bit]
  exact (measurableSet_singleton bit).preimage
    ((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_snd))

theorem branch_joint (μ : Measure Ω) (E : Set Ω) (bit : Bool) :
    (law μ (uniform (n+1))).real
      (Prod.fst ⁻¹' E ∩ branchSet D f k p watch w a b xs bit) = μ.real E * (1 / 2) := by
  rw [branchSet_eq D f k p watch good w first pos bit]
  exact bit_law μ E bit

theorem branch_half (μ : Measure Ω) [IsProbabilityMeasure μ] (bit : Bool) :
    (law μ (uniform (n+1))).real (branchSet D f k p watch w a b xs bit) = 1 / 2 := by
  simpa using branch_joint D f k p watch good w first pos μ Set.univ bit

theorem original_half (μ : Measure Ω) [IsProbabilityMeasure μ] (bit : Bool) :
    (law μ (uniform (n+1))).real {ω | Mark a b xs k p watch bit
      (D.controller.source.game.run (bitPlayer n k p a b xs watch) k w ω)} = 1 / 2 := by
  rw [← D.original]
  exact branch_half D Data.unchanged k p watch good w first pos μ bit

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
