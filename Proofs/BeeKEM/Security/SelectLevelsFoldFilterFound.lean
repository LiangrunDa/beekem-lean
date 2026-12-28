module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFilterCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open TracePlan
open Cost (Tick ViewBound someOf someOf_steps scanBound scan_poly)
open Wide.Select.Meter.Log (Tables records extract extract_value extract_steps extractBound
  extract_poly fits some_value)

namespace RosterTest

variable {i : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k N : Nat}
    {b : User m} {s : View} {R : Tables m} {a : Fin 3}

open Turns (visible)
open Renewal (Lag Excess)

theorem dark : Found k i t 0 ↔ Unseen i t := by
  simp only [Found,Cause,Unseen,visible]
  constructor
  · rintro ⟨b,on,s,leak,bad⟩
    exact ⟨b,s,leak,on,by simpa using bad⟩
  rintro ⟨b,s,leak,on,no⟩
  exact ⟨b,on,s,leak,.inl ⟨trivial,no⟩⟩

theorem behind : Found k i t 1 ↔
    ∃ b, Sum.inl b ∈ roster i t ∧ ∃ s, Query.compromise b s ∈ t.log ∧
      visible t s ∧ Lag k i t b s := by simp [Found,Cause]

theorem ahead : Found k i t 2 ↔
    ∃ b, Sum.inl b ∈ roster i t ∧ ∃ s, Query.compromise b s ∈ t.log ∧
      visible t s ∧ Excess k i t b s := by simp [Found,Cause]

theorem all_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) (pos : 0 < k) :
    Found k i t 0 ∨ Found k i t 1 ∨ Found k i t 2 ↔ ¬ InitialClear k i t := by
  rw [dark,behind,ahead]
  constructor
  · rintro (no | ⟨b,on,s,leak,lit,lag⟩ | ⟨b,on,s,leak,lit,extra⟩)
    · exact Renewal.unseen_hit pos no
    · exact fun clear ↦ ((Renewal.split run hit on leak lit).mpr (.inl lag)).not_ge
        (initial_clear_iff.mp clear b on s leak)
    exact fun clear ↦ ((Renewal.split run hit on leak lit).mpr (.inr extra)).not_ge
      (initial_clear_iff.mp clear b on s leak)
  intro conflict
  rcases (Renewal.initial_iff run pos hit).mp conflict with no | ⟨b,on,s,leak,lit,_,bad⟩
  · exact .inl no
  rcases bad with old | late
  · exact .inr (.inl ⟨b,on,s,leak,lit,old⟩)
  exact .inr (.inr ⟨b,on,s,leak,lit,late⟩)

end RosterTest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
