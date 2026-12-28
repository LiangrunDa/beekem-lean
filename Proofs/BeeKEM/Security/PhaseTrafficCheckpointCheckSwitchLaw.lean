module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitchReceipts
public import Proofs.BeeKEM.Security.LiveBroadcastCommonLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

namespace Switch

open Live.Wave
open Paths (Path verifyList)

variable {P : Suite} {Ω : Type} {n : Nat}

open MeasureTheory Growing.RepeatedRecovery.Broadcast.CommonRound

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def chance (vote : Bool → Bool → Bool) : ℝ :=
  ∑ p : Bool × Bool, if vote p.1 p.2 then (1/2)^2 else 0

theorem chance_xor : chance Bool.xor = 1/2 := by
  simp [chance,Fintype.sum_prod_type]
  norm_num

def cell (n : Nat) (E : Set Ω) (p : Bool × Bool) : Set (Coins Ω (Bits (n+1))) :=
  {ω | ω.1 ∈ E ∧ ω.2 0 0 = p.1 ∧ ω.2 1 0 = p.2}

omit [IsProbabilityMeasure μ] in
theorem cell_measure (n : Nat) (E : Set Ω) (p : Bool × Bool) :
    (law μ (uniform (n+1))).real (cell n E p) = μ.real E * (1/2)^2 := by
  let tag := fun d : Nat ↦ if d = 0 then p.1 else p.2
  have shape : cell n E p =
      {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ ∀ j < 2, ω.2 j 0 = tag j} := by
    ext ω
    refine and_congr Iff.rfl ⟨?_,fun h ↦ ⟨h 0 (by decide),h 1 (by decide)⟩⟩
    intro h j lt
    interval_cases j
    · exact h.1
    exact h.2
  rw [shape]
  exact first_bits _ _ _ _

theorem cell_measurable {E : Set Ω} (hE : MeasurableSet E) (p : Bool × Bool) :
    MeasurableSet (cell n E p) :=
  (hE.preimage measurable_fst).inter
    (((measurableSet_singleton _).preimage ((measurable_pi_apply 0).comp
      ((measurable_pi_apply 0).comp measurable_snd))).inter
      ((measurableSet_singleton _).preimage ((measurable_pi_apply 0).comp
        ((measurable_pi_apply 1).comp measurable_snd))))

theorem vote_probability (n : Nat) {E : Set Ω} (hE : MeasurableSet E)
    (vote : Bool → Bool → Bool) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ vote (ω.2 0 0) (ω.2 1 0) = true} =
      μ.real E * chance vote := by
  let event := fun p : Bool × Bool ↦ if vote p.1 p.2 then cell n E p else ∅
  have disjoint : Pairwise (fun a b ↦ Disjoint (event a) (event b)) := by
    intro a b ne
    unfold event
    split_ifs <;> try simp
    refine Set.disjoint_left.mpr ?_
    rintro ω ⟨_,one,two⟩ ⟨_,three,four⟩
    exact ne (Prod.ext (one.symm.trans three) (two.symm.trans four))
  have meas (p) : MeasurableSet (event p) := by
    unfold event
    split
    · exact cell_measurable hE p
    exact MeasurableSet.empty
  have eq : {ω : Coins Ω (Bits (n+1)) | ω.1 ∈ E ∧ vote (ω.2 0 0) (ω.2 1 0) = true} =
      ⋃ p, event p := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨inE,yes⟩
      exact ⟨(ω.2 0 0,ω.2 1 0),by simp [event,cell,yes,inE]⟩
    rintro ⟨p,got⟩
    unfold event at got
    split at got
    · rename_i on
      obtain ⟨inE,fst,snd⟩ := got
      exact ⟨inE,by rw [fst,snd,on]⟩
    contradiction
  rw [eq,measureReal_iUnion_fintype disjoint meas,chance,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  unfold event
  split
  · exact cell_measure _ _ _ _
  simp

variable (D : Data (User 2) Ω P (n+1)) (f : Transform Ω (n+1))
    (spill : Bool) (hidden : Ω → Bool) (vote : Bool → Bool → Bool)

theorem joint {E : Set Ω} (hE : MeasurableSet E) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ Game.Accept 1 true ((D.derived f).game.run
      ((actor spill (bits P n (hidden ω.1) vote)).player 31) 1 (fun _ ↦ false) ω)} =
      μ.real E * chance vote := by
  apply Eq.trans _ (vote_probability μ n hE vote)
  apply congrArg (law μ (uniform (n+1))).real
  ext ⟨x,y⟩
  exact and_congr Iff.rfl (ideal_accept spill (hidden x) vote D f x y)

theorem probability :
    (law μ (uniform (n+1))).real {ω | Game.Accept 1 true ((D.derived f).game.run
      ((actor spill (bits P n (hidden ω.1) vote)).player 31) 1 (fun _ ↦ false) ω)} =
      chance vote := by
  simpa only [Set.mem_univ,true_and,probReal_univ,one_mul] using
    joint μ D f spill hidden vote MeasurableSet.univ

theorem half :
    (law μ (uniform (n+1))).real {ω | Game.Accept 1 true ((D.derived f).game.run
      ((actor spill (bits P n (hidden ω.1) Bool.xor)).player 31) 1 (fun _ ↦ false) ω)} =
      1/2 :=
  (probability μ D f spill hidden Bool.xor).trans chance_xor

end Switch

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
