module

public import Proofs.BeeKEM.Security.SelectLevelsJournalUniversal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {k H r : Nat} {hh : 0 < h} {t : Transcript (User m)}

theorem real_iff :
    RealLog q hh k t ↔ Nat.clog 2 (q+2) < h ∧
      ∃ rs : List (Request (User m)), rs.length ≤ q+1 ∧ t = Script.output rs t.guess := by
  constructor
  · intro yes
    cases yes with
    | mk K e f x y w B limit room _ =>
      let D := generate m q h hh K e
      obtain ⟨rs,len,eq⟩ := Script.extract D f k (x,y) w B
      exact ⟨room,rs,len.trans_le (limit.length _ _ _ _),eq⟩
  rintro ⟨room,rs,size,eq⟩
  exact eq.symm ▸ Script.real hh room k rs t.guess size

theorem RealLog.change (run : RealLog q hh k t) (high : 0 < H) (room : Nat.clog 2 (q+2) < H)
    (r : Nat) : RealLog q high r t :=
  real_iff.mpr ⟨room,(real_iff.mp run).2⟩

theorem RealLog.through (run : RealLog q hh k t) (i : Slot q) :
    (Evidence.byLog q h k t).Valid (Profile.through m h i) ↔
      PrefixClock.Clear k (i.val+1) t.log := by
  rw [← PrefixClock.through_iff hh (i := i)]
  cases run with
  | mk K e f x y w B limit room inj =>
    rw [Evidence.byLog_eq inj]
    have eq := Evidence.actual_valid (M := Profile.through m h i) hh K e f k x y w B limit room
      (HeaderLog.equalities_faithful (Wide.table x))
    exact eq.trans (and_iff_right (Profile.through_sources i
      (allocated_derived hh K e f k x y w B limit room)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
