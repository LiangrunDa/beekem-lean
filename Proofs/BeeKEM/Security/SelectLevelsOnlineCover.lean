module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineTrial
public import Proofs.BeeKEM.Security.SelectLevelsConeLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

open TracePlan (required Feasible)

variable {M : Profile m q} {E : Evidence m q h} {k : Nat}

theorem fixed_valid (ok : E.Valid M) (sub : Neighborhood.Sub M.leaves F) :
    (fixed F E).Valid M :=
  ⟨sub.1,fun j ↦ ⟨fun pos ↦ sub.2 j (decide_eq_true pos),(ok.2 j).2⟩⟩

theorem pick_valid (hh : 0 < h) (safe : F.OutsideWallet t.log k) :
    (Evidence.byLog q h k t).Valid (pick F hh t).profile := by
  have free : (pick F hh t).profile.leaves.OutsideWallet t.log k := by
    rwa [Code.leaves]
  obtain ⟨ini,row⟩ := (Evidence.wallet (z := HeaderLog.label (Evidence.separate m q h))).mp free
  refine ⟨ini,fun j ↦ ⟨row j,?_⟩⟩
  rw [pick,profile_choose]
  exact (((fixed F (Evidence.byLog q h 0 t)).optimal_valid).2 j).2

theorem pick_zero (F : Mask m q) (hh : 0 < h) (t : Transcript (User m)) :
    (Evidence.byLog q h 0 t).Valid (pick F hh t).profile := by
  apply pick_valid hh
  rw [← (Code.seed F hh).leaves]
  exact Profile.outside_zero _ _

theorem pick_full (hh : 0 < h) :
    (pick F hh t).profile.keep i = h ↔
      Feasible h i t ∧ Neighborhood.Sub (required hh i t).leaves F := by
  constructor
  · intro high
    have ok := pick_zero F hh t
    have sub := (TracePlan.least_required hh ok high.ge).leaves
    rw [Code.leaves] at sub
    exact ⟨TracePlan.full_of_valid ok high.ge,sub⟩
  rintro ⟨ready,sub⟩
  rw [pick,profile_choose]
  exact TracePlan.full_of_valid (fixed_valid (TracePlan.required_valid hh ready) sub)
    (TracePlan.required_deep hh i t).ge

def Covers (F : Mask m q) (hh : 0 < h) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) : Prop :=
  F.OutsideWallet t.log k ∧ Neighborhood.Sub (required hh i t).leaves F

theorem covers_iff (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1)) :
    Covers F hh k i t ↔ F.OutsideWallet t.log k ∧ (pick F hh t).profile.keep i = h := by
  rw [Covers,pick_full hh,and_iff_right (Cone.feasible run up)]

theorem exists_cover (hh : 0 < h) (ready : Feasible h i t) :
    (∃ F, Covers F hh k i t) ↔ (Evidence.byLog q h k t).optimal.keep i = h := by
  rw [TracePlan.full_iff hh,and_iff_right ready]
  exact ⟨fun ⟨_,safe,sub⟩ ↦ safe.down sub.1 sub.2,
    fun safe ↦ ⟨_,safe,fun _ ↦ id,fun _ ↦ id⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
