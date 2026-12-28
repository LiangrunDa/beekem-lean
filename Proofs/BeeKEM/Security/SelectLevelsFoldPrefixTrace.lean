module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixTrim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

def Well (a b : Nat) (xs : List (Query (User m))) : Prop :=
  (b ≤ a → Trim a xs) ∧ (a < b → Late a xs)

theorem Well.step {s v : GroupAt m P} (tail : Well a (boundary v) xs) (pos : 0 < a)
    (move : Move s v (Roster.item x)) : Well a (boundary s) (x :: xs) := by
  constructor
  · intro before
    by_cases le : boundary v ≤ a
    · apply (tail.1 le).cons
      intro e he
      rcases move.number with ⟨_,none⟩ | ⟨advance,_⟩
      · exact (none _ he).trans_lt pos
      exact (move.upper e he).trans_lt (by omega)
    exact (tail.2 (Nat.lt_of_not_ge le)).trim pos (move.hit before (Nat.lt_of_not_ge le))
  intro after
  have mono : boundary s ≤ boundary v := by
    rcases move.number with ⟨stay,_⟩|⟨next,_⟩ <;> omega
  exact (tail.2 (after.trans_le mono)).cons fun e he ↦ (move.lower _ he).imp_right after.trans_le

theorem well_trace (I : Public.Inputs (User m) P) (out : Public.Root (User m) P → Bits n)
    (bits : Nat → Bits n) (w : Nat → Bool) (k c : Nat) (s : Public.State (User m) P)
    (A : Phase.Play (User m) P n) (pos : 0 < a) (reg : Regular s.1) :
    Well a (boundary s.1) (Phase.trace I out bits w k c s A).log := by
  induction A generalizing s c with
  | stop =>
    exact ⟨fun _ ↦ ⟨rfl,(fun _ h ↦ nomatch h),fun _ _ ↦ rfl⟩,fun _ _ _ ↦ rfl⟩
  | ask req next ih =>
    rw [Phase.trace]
    dsimp only [Transcript.record]
    have move := Move.plain I k s reg req
    exact (ih _ _ _ move.reg).step pos move

theorem trim (run : Replay.RealLog q hh k t) (pos : 0 < a) : Trim a t.log := by
  cases run with
  | mk K e f x y w B limit room inj =>
    rw [← Phase.trace_eq]
    exact (well_trace _ _ _ _ _ _ (none,∅) _ pos trivial).1 pos

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
