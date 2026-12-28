module

public import Proofs.BeeKEM.Security.PhaseRepeatedRecord

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

open MeasureTheory SingleChallenge

def Path (a b : U) (xs : List U) (k r d : Nat) (v : Nat → Bool) (tr : Transcript U) : Prop :=
  Record a b xs k (schedule r d v) tr ∧ tr.guess = v d

variable {v : Nat → Bool} {d : Nat} {tr : Transcript U}

theorem Path.accepted (event : Path a b xs k r d v tr) :
    Game.Accept k true tr ↔
      (∀ j < d, 0 < k ∧ k ≤ if v j then r+1 else r) ∧ v d = true := by
  rw [Game.Accept,event.1.safe,event.2]
  simp only [schedule,List.forall_mem_ofFn_iff,Fin.forall_iff]

theorem Path.disjoint {u : Nat → Bool} (ne : ∃ j < d+1, v j ≠ u j) :
    Disjoint {tr | Path a b xs k r d v tr} {tr | Path a b xs k r d u tr} := by
  refine Set.disjoint_left.mpr ?_
  rintro tr left right
  obtain ⟨j,lt,diff⟩ := ne
  by_cases eq : j = d
  · subst j
    exact diff (left.2.symm.trans right.2)
  exact diff ((schedule_iff _ _ _ _).mp (left.1.unique right.1) _ (by omega))

variable {Ω : Type} [DecidableEq U] (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (good : (a :: b :: xs).Nodup) (k r d : Nat) (v : Nat → Bool)

local notation "A" => actor a b xs (chain r d)
local notation "test" => Path a b xs k r d v

include good

theorem path_iff (x : Ω) (t : Nat → Bits (n+1)) :
    test ((D.derived f).game.run A k (fun _ ↦ false) (x,t)) ↔
      ∀ j < d+1, signal t j = v j := by
  obtain ⟨actual,last⟩ := ideal_record D f k x t good r d
  constructor
  · rintro ⟨given,guess⟩ j lt
    by_cases eq : j = d
    · subst j
      exact last.symm.trans guess
    exact (schedule_iff _ _ _ _).mp (actual.unique given) j (by omega)
  · intro ok
    have eq := (schedule_iff r d (signal t) v).mpr (fun j lt ↦ ok j (by omega))
    exact ⟨eq ▸ actual,last.trans (ok d (Nat.lt_succ_self d))⟩

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem path_joint (E : Set Ω) (he : MeasurableSet E) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ test
      ((D.derived f).game.run A k (fun _ ↦ false) ω)} = μ.real E * (1 / 2)^(d+1) := by
  have eq : {ω | ω.1 ∈ E ∧ test ((D.derived f).game.run A k (fun _ ↦ false) ω)} =
      {ω | ω.1 ∈ E ∧ ∀ j < d+1, signal ω.2 j = v j} := by
    ext ⟨x,t⟩
    exact and_congr Iff.rfl (path_iff D f good k r d v x t)
  rw [eq]
  exact signal_joint μ E he _ _

theorem path_rate :
    (law μ (uniform (n+1))).real {ω | test ((D.derived f).game.run A k (fun _ ↦ false) ω)} =
      (1 / 2)^(d+1) := by
  simpa using path_joint D f good k r d v μ Set.univ MeasurableSet.univ

theorem path_original :
    (law μ (uniform (n+1))).real {ω | test (D.controller.source.game.run A k (fun _ ↦ false) ω)} =
      (1 / 2)^(d+1) := by
  rw [← D.original]
  exact path_rate D Data.unchanged good k r d v μ

theorem scored_path (wait : ∀ j < d, 0 < k ∧ k ≤ if v j then r+1 else r)
    (last : v d = true) :
    (law μ (uniform (n+1))).real {ω | let tr := (D.derived f).game.run A k (fun _ ↦ false) ω
      test tr ∧ Game.Accept k true tr} = (1 / 2)^(d+1) := by
  have eq (tr : Transcript U) : test tr ∧ Game.Accept k true tr ↔ test tr :=
    ⟨And.left,fun ok ↦ ⟨ok,ok.accepted.mpr ⟨wait,last⟩⟩⟩
  simp only [eq]
  exact path_rate D f good k r d v μ

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
