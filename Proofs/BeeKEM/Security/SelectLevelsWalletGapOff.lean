module

public import Proofs.BeeKEM.Security.SelectLevelsJournalRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.WalletGap

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Timing (counter EntryLog)
open Turns (visible atSlot)
open TracePlan (required Feasible)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits later_steps lastAdd_steps laterBound addBound later_poly)
open PrefixClock (Entry)

variable {i j : Slot q} {hh : 0 < h} {k d N : Nat} {t : Transcript (User m)}
    {x : User m} {s : View} {M : Profile m q} {R : Tables m}

open AncestorCheck (Candidate Token age clash linked probeFee stage stageFee allowed stage_step
  measureAge measureAge_value measureAge_steps ageFee age_poly pack age_le candidates mem_candidates)

variable {u : Option (Slot q)} {b : Fin 3}

def Off (M : Profile m q) (x : User m) : Option (Slot q) → Prop
  | none => M.initial x = false
  | some j => M.keep j = 0

theorem off (leak : Query.compromise x s ∈ t.log) (bad : clash M t k x s u)
    {N : Profile m q} (free : N.leaves.OutsideWallet t.log k) : Off N x u := by
  have avoid := AncestorCheck.outside_iff.mp free x s leak u
  cases u with
  | none => exact Bool.eq_false_iff.mpr fun on ↦ avoid ⟨on,bad.2⟩
  | some j =>
    exact Nat.eq_zero_of_not_pos fun pos ↦
      avoid ⟨⟨decide_eq_true pos,bad.1.2⟩,bad.2⟩

theorem excluded (leak : Query.compromise x s ∈ t.log) (bad : clash M t k x s u)
    {N : Profile m q} (ok : (Evidence.byLog q h k t).Valid N) : Off N x u :=
  off leak bad (TracePlan.valid_iff.mp ok).2

theorem earlier (leak : Query.compromise x s ∈ t.log)
    (bad : clash (Profile.through m h i) t k x s (some j))
    (hh : 0 < h) (full : (Evidence.byLog q h k t).optimal.keep i = h) : j < i := by
  have le : j ≤ i := Profile.through_le (of_decide_eq_true bad.1.1)
  have zero : (Evidence.byLog q h k t).optimal.keep j = 0 :=
    excluded leak bad (Evidence.optimal_valid (Evidence.byLog q h k t))
  exact lt_of_le_of_ne le fun eq ↦ hh.ne' (full.symm.trans (eq ▸ zero))

def Outcome (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (x : User m) (s : View) (u : Option (Slot q)) :=
  clash (Profile.through m h i) t k x s u ∧
    Off (required hh i t) x u ∧ Off (Evidence.byLog q h k t).optimal x u ∧
    (∀ M, (Evidence.byLog q h k t).Valid M → Off M x u) ∧
    (∀ j, u = some j → j < i)

theorem outcome (hh : 0 < h) (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (leak : Query.compromise x s ∈ t.log)
    (bad : clash (Profile.through m h i) t k x s u) : Outcome hh k i t x s u := by
  refine ⟨bad,off leak bad ((TracePlan.full_iff hh).mp full).2,
    excluded leak bad (Evidence.optimal_valid _),fun _ ok ↦ excluded leak bad ok,?_⟩
  rintro j rfl
  exact earlier leak bad hh full

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.WalletGap
