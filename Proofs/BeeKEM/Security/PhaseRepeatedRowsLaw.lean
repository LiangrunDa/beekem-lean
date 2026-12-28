module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

open MeasureTheory SingleChallenge

variable {Ω : Type}
    (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (good : (a :: b :: xs).Nodup) (k r d : Nat)
    (limit : Cycles.budget xs.length (chain r d) ≤ q+1)
    (v : Fin d → Bool)

local notation "A" => Cycles.actor a b xs (chain r d)
local notation "label" => description m q xs.length r d v

include good limit

theorem path (guess : Bool) (ω : Coins Ω (Bits (n+1))) :
    let t := (D.derived f).game.run A k (fun _ ↦ false) ω
    received q xs.length t = label ∧ t.guess = guess ↔
      Path a b xs k r d (word v guess) t :=
  recorded (ideal_record D f k ω.1 ω.2 good r d).1 (funded limit _) limit _ _

theorem every (ω : Coins Ω (Bits (n+1))) :
    let t := (D.derived f).game.run A k (fun _ ↦ false) ω
    received q xs.length t ∈ Set.range (description m q xs.length r d) := by
  intro t
  let chosen (i : Fin d) := signal ω.2 i.val
  refine ⟨chosen,?_⟩
  have event : Path a b xs k r d (word chosen t.guess) t := by
    apply (path_iff D f good k r d _ ω.1 ω.2).mpr
    intro j lt
    by_cases early : j < d
    · simp [word,early,chosen]
    · have eq : j = d := by omega
      subst j
      rw [word_at]
      exact (ideal_record D f k ω.1 ω.2 good r d).2.symm
  exact (((path D f good k r d limit chosen t.guess ω).mpr event).1).symm

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem joint (guess : Bool) (E : Set Ω) (meas : MeasurableSet E) :
    (law μ (uniform (n+1))).real {ω | let t := (D.derived f).game.run A k (fun _ ↦ false) ω
      ω.1 ∈ E ∧ received q xs.length t = label ∧ t.guess = guess} = μ.real E * (1/2)^(d+1) := by
  have eq : {ω | let t := (D.derived f).game.run A k (fun _ ↦ false) ω
      ω.1 ∈ E ∧ received q xs.length t = label ∧ t.guess = guess} =
      {ω | ω.1 ∈ E ∧ Path a b xs k r d (word v guess)
        ((D.derived f).game.run A k (fun _ ↦ false) ω)} := by
    ext ω
    exact and_congr Iff.rfl (path D f good k r d limit v guess ω)
  rw [eq]
  exact path_joint D f good k r d _ μ E meas

theorem scored (pos : 0 < k) (small : k ≤ r) :
    (law μ (uniform (n+1))).real {ω | let t := (D.derived f).game.run A k (fun _ ↦ false) ω
      received q xs.length t = label ∧ Game.Accept k true t} = (1/2)^(d+1) := by
  have eq : {ω | let t := (D.derived f).game.run A k (fun _ ↦ false) ω
      received q xs.length t = label ∧ Game.Accept k true t} =
      {ω | Path a b xs k r d (word v true) ((D.derived f).game.run A k (fun _ ↦ false) ω)} := by
    ext ω
    have iff := path D f good k r d limit v true ω
    constructor
    · exact fun ok ↦ iff.mp ⟨ok.1,ok.2.2⟩
    · intro hit
      refine ⟨(iff.mpr hit).1,hit.accepted.mpr ⟨?_,word_at v true⟩⟩
      exact fun _ _ ↦ ⟨pos,by split <;> omega⟩
  rw [eq]
  exact path_rate D f good k r d _ μ

theorem scored_original (pos : 0 < k) (small : k ≤ r) :
    (law μ (uniform (n+1))).real {ω | let t := D.controller.source.game.run A k (fun _ ↦ false) ω
      received q xs.length t = label ∧ Game.Accept k true t} = (1/2)^(d+1) := by
  rw [← D.original]
  exact scored D Data.unchanged good k r d limit v μ pos small

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
