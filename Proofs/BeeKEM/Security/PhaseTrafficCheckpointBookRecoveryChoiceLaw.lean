module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryChoiceRun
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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

namespace Choice

open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

open MeasureTheory
open Lottery.Retry (mean)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def mode : DrawCode tosses (fun _ ↦ Bool) := fun _ i ↦ ⟨coin i.val,1⟩

theorem balanced (w : Bool → Set Ω) (v : Bool → Set Ω)
    (mw : ∀ b, MeasurableSet (w b)) (mv : ∀ b, MeasurableSet (v b))
    (pair : ∀ x, (∀ b, x ∈ w b ↔ x ∈ v b) ∨ (∀ b, x ∈ w b ↔ x ∈ v (!b))) :
    μ.real (w false) + μ.real (w true) = μ.real (v false) + μ.real (v true) := by
  have u : w false ∪ w true = v false ∪ v true := by
    ext x
    simp only [Set.mem_union]
    rcases pair x with h | h
    · rw [h,h]
    rw [h,h]
    exact or_comm
  have i : w false ∩ w true = v false ∩ v true := by
    ext x
    simp only [Set.mem_inter_iff]
    rcases pair x with h | h
    · rw [h,h]
    rw [h,h]
    exact and_comm
  rw [← measureReal_union_add_inter (mw true),u,i,measureReal_union_add_inter (mv true)]

variable (n : Nat)

def observations (w : Coins Ω (Bits (n+1))) : Bits 3 := fun i ↦ w.2 i.val 0

theorem measurable_observations :
    Measurable (observations (Ω := Ω) n) :=
  Measurable.of_eval fun i ↦
    (measurable_pi_apply 0).comp ((measurable_pi_apply i.val).comp measurable_snd)

theorem mass (p : Bits 3) :
    (law μ (uniform (n+1))).real {w | observations n w = p} = (1/2)^3 := by
  let bit := fun i : Nat ↦ if h : i < 3 then p ⟨i,h⟩ else false
  have eq : {w : Coins Ω (Bits (n+1)) | observations n w = p} =
      {w | w.1 ∈ Set.univ ∧ ∀ i < 3, w.2 i 0 = bit i} := by
    ext w
    simp only [Set.mem_ofPred,Set.mem_univ,true_and]
    constructor
    · intro h i hi
      rw [show bit i = p ⟨i,hi⟩ from dite_eq_left hi]
      exact congrFun h ⟨i,hi⟩
    intro h
    funext i
    change w.2 i.val 0 = p i
    simpa only [bit,dite_eq_left i.isLt] using h i.val i.isLt
  rw [eq,first_bits,probReal_univ,one_mul]

def result (vote : Vote) (b : Bool) (p : Bits 3) := vote b (p 0) (p 1) (p 2)

noncomputable def chance (vote : Vote) (b : Bool) : ℝ :=
  ∑ p : Bits 3, if result vote b p then (1/2)^3 else 0

noncomputable def baseline (vote : Vote) : ℝ :=
  (chance vote false + chance vote true) / 2

def event (vote : Vote) (b : Bool) : Set (Coins Ω (Bits (n+1))) :=
  {w | result vote b (observations n w) = true}

theorem measurable_event (vote : Vote) (b : Bool) :
    MeasurableSet (event (Ω := Ω) n vote b) :=
  (measurableSet_singleton true).preimage
    ((measurable_of_finite (result vote b)).comp (measurable_observations n))

theorem chance_eq (vote : Vote) (b : Bool) :
    (law μ (uniform (n+1))).real (event n vote b) = chance vote b := by
  let C : Bits 3 → Set (Coins Ω (Bits (n+1))) :=
    fun p ↦ if result vote b p then {w | observations n w = p} else ∅
  have disjoint : Pairwise (fun a b ↦ Disjoint (C a) (C b)) := by
    intro a b ne
    unfold C
    split_ifs <;> try simp
    exact Set.disjoint_left.mpr fun _ h g ↦ ne (h.symm.trans g)
  have meas (p) : MeasurableSet (C p) := by
    unfold C
    split
    · exact (measurableSet_singleton p).preimage (measurable_observations n)
    exact MeasurableSet.empty
  have eq : event (Ω := Ω) n vote b = ⋃ p, C p := by
    ext w
    simp [event,C,Set.mem_iUnion]
  rw [eq,measureReal_iUnion_fintype disjoint meas,chance]
  refine Finset.sum_congr rfl ?_
  intro p _
  unfold C
  split
  · exact mass μ n p
  simp

variable (vote : Vote) (turn : Bool → Ω → Bool)

def score (b : Bool) : Set (Coins Ω (Bits (n+1))) :=
  {w | result vote (turn b w.1) (observations n w) = true}

theorem measurable_score (measure : ∀ b, Measurable (turn b)) (b : Bool) :
    MeasurableSet (score n vote turn b) :=
  (measurableSet_singleton true).preimage
    ((measurable_of_finite (fun p : Bool × Bits 3 ↦ result vote p.1 p.2)).comp
      (((measure b).comp measurable_fst).prodMk (measurable_observations n)))

theorem probability (z : Nat) (measure : ∀ b, Measurable (turn b))
    (opp : ∀ x, turn false x ≠ turn true x) :
    ((uniform (tosses z)).prod (law μ (uniform (n+1)))).real
      (Private.event mode z (score n vote turn)) = baseline vote := by
  rw [Private.average _ _ _ _ (measurable_score _ _ _ measure)]
  change mean (fun i : Fin 2 ↦
    (law μ (uniform (n+1))).real (score n vote turn (Private.fix mode i.val z))) = _
  rw [mean,Fin.sum_univ_two,Nat.cast_ofNat]
  let M := law μ (uniform (n+1))
  have swap := balanced M (score n vote turn) (event n vote)
    (measurable_score _ _ _ measure) (measurable_event _ _) (by
      intro w
      cases a : turn false w.1 <;> cases b : turn true w.1
      · exact (opp w.1 (a.trans b.symm)).elim
      · left
        intro c
        cases c <;> simp only [score,event,Set.mem_ofPred,a,b]
      · right
        intro c
        cases c <;> simp only [score,event,Set.mem_ofPred,a,b,Bool.not_true,Bool.not_false]
      exact (opp w.1 (a.trans b.symm)).elim)
  change (M.real (score n vote turn false) + M.real (score n vote turn true)) / 2 = _
  rw [swap,baseline]
  simp only [M,chance_eq]

def tableCount (vote : Vote) :=
  (Finset.univ.filter (fun p : Bool × Bits 3 ↦ result vote p.1 p.2)).card

theorem baseline_count : baseline vote = tableCount vote / (16 : ℝ) := by
  rw [tableCount,Finset.card_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have scale (b) : chance vote b = (∑ p : Bits 3, if result vote b p then (1:ℝ) else 0) * (1/2)^3 := by
    rw [chance,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro p _
    split <;> simp
  rw [baseline,scale,scale]
  ring

end Choice

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
