module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open HeldOut (Trace)
open IdealSecret SingleChallenge
open Cost (Tick)
open Growing.All (People second guests)
open LocalCycles.Meter

namespace Roster

variable {m n k q p d r : Nat} {P : Suite} {Ω : Type}

open MeasureTheory
open LocalCycles (base history startLog names)
open Growing (receipt)

variable (choose : SelectSize P m) (D : Data (People m) Ω P (n+1))
    (f : Transform Ω (n+1)) (k r d : Nat)

local notation "B" => ballot P n m r d choose
local notation "A" => Dispatch.player (Ballot.dispatch (B))

theorem history_of_run (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    let j := (choose (D.initial ω.1)).value.val
    let T := (D.derived f).game.run A k w ω
    Query.update 0 (j+4) ∈ T.log ∧ Query.challenge 0 (j+5) (j+4) ∈ T.log ∧
      (names T).length = d ∧ challengeCount T.log = d+1 ∧
      (BeePred T.dag k T.log ↔ d = 0 ∨ 0 < k ∧ k ≤ r) ∧
      ∀ a ∈ names T, ∀ b ∈ names T, a ≠ b → ConcurrentPair T a b := by
  let j := (choose (D.initial ω.1)).value
  let t := team j r d
  let C := Binary.program P n t.good r d
  let T := (D.derived f).game.run A k w ω
  obtain ⟨work,_,len,done⟩ := LocalCycles.played t.good r d C.pick C.judge D f k w ω
  have run : LocalCycles.Reached 0 (second m) t.guests r work T := done
  have test : Query.update 0 (j.val+4) ∈ T.log ∧
      Query.challenge 0 (j.val+5) (j.val+4) ∈ T.log := by
    obtain ⟨rows,_,log,_⟩ := run
    rw [log,history,startLog,cut]
    simp [receipt]
  refine ⟨test.1,test.2,?_,?_,?_,?_⟩
  · rw [run.names_eq,len]
  · rw [run.count,len]
  · rw [run.safe_iff,←List.length_eq_zero_iff,len]
  rw [run.names_eq]
  exact fun _ ha _ hb ne ↦ run.together ha hb ne

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

local notation "L" => law μ (uniform (n+1))

omit [IsProbabilityMeasure μ] in
theorem joint (E : Set Ω) :
    (L).real {ω | ω.1 ∈ E ∧ Game.Accept k true
      ((D.derived f).game.run A k (fun _ ↦ false) ω)} = μ.real E * Binary.ideal k r d := by
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ Game.Accept k true
      ((D.derived f).game.run A k (fun _ ↦ false) ω)} =
      {ω | ω.1 ∈ E ∧ (d = 0 ∨ 0 < k ∧ k ≤ r) ∧ ω.2 d 0 = true} := by
    ext ⟨x,tape⟩
    exact and_congr Iff.rfl ((B).accepted_iff D f k x tape)
  rw [eq,Binary.ideal]
  split
  · next gate =>
      simp only [gate,true_and]
      exact Binary.vote_rate μ d E
  · next closed => simp [closed]

theorem curve :
    (D.derived f).game.outputProb L A k true (fun _ ↦ false) = Binary.ideal k r d := by
  simpa [Game.outputProb] using joint choose D f k r d μ Set.univ

theorem support (room : m+2 ≤ 2^(n+1)) (work : List (People m))
    (len : work.length = d) (wait : d = 0 ∨ 0 < k ∧ k ≤ r) :
    0 < (L).real ((B).successful D f k work) ↔
      0 < μ.real {x | ∀ a ∈ work, a.val < (choose (D.initial x)).value.val+2} := by
  rw [(B).support_iff μ D f k work room]
  have eq : {x | ((B).team D x).allows k work} =
      {x | ∀ a ∈ work, a.val < (choose (D.initial x)).value.val+2} := by
    ext x
    rw [Set.mem_ofPred,Set.mem_ofPred,current,Team.allows]
    exact ⟨fun yes a ha ↦ member.mp (yes.2.2 ha),fun yes ↦
      ⟨wait,len.symm,fun a ha ↦ member.mpr (yes a ha)⟩⟩
  rw [eq]

end Roster

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
