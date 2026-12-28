module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPair
public import Proofs.BeeKEM.Security.SelectLevelsOmitted

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

open Phase.Private.Single

variable (F : Mask m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def retained (x : Draw P m q h) (t : Transcript (User m)) : Prop :=
  let M := (pick F hh t).profile
  test t = true ∧ M.keep i = h ∧ M.Admitted hh k t (HeaderLog.equalities (table x))

def cell (c : Code F h) (x : Draw P m q h) (t : Transcript (User m)) : Prop :=
  score test hh i c t = true ∧ c.profile.Admitted hh k t (HeaderLog.equalities (table x))

theorem cell_iff (c : Code F h) (x : Draw P m q h) (t : Transcript (User m)) :
    cell F test hh k i c x t ↔ retained F test hh k i x t ∧ pick F hh t = c := by
  rw [cell,score_iff]
  constructor
  · rintro ⟨⟨high,rfl,hit⟩,ok⟩
    exact ⟨⟨hit,high,ok⟩,rfl⟩
  rintro ⟨⟨hit,high,ok⟩,rfl⟩
  exact ⟨⟨high,rfl,hit⟩,ok⟩

theorem retained_of_cover {x : Draw P m q h} (inj : Function.Injective (table x))
    (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)
    (lim : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) :
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run B k w (x,y))
    test t = true → IsUpdate t.log (i.val+1) → Covers F hh k i t →
      retained F test hh k i x t := by
  intro D t hit up cover
  have run : Replay.RealLog q hh k t := .mk K e f x y w B lim room inj
  obtain ⟨free,high⟩ := (covers_iff run up).mp cover
  refine ⟨hit,high,?_⟩
  apply (Profile.admitted_iff_valid hh _ k K e f x y w B lim room
    (fun a b same ↦ congrArg _ (inj same))).mpr
  have ok := pick_valid hh free
  rw [Evidence.byLog_eq inj] at ok
  exact ok

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))
    (pos : ∀ t, test t = true → t.guess = true)

include limit room pos in
theorem watched (c : Code F h) (x : Draw P m q h) (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let r := Screen.view D f k (Levels.watched c.profile A x) x p
    let t := Screen.view D f k (A (Derived.tags x)) x p
    score test hh i c r = true ↔ cell F test hh k i c x t := by
  intro D r t
  have eq : r.guess = true → r = t := watched_positive _ hh K e f k A x p
  have both := watched_true c.profile hh K e f k A x p limit room
  constructor
  · intro good
    have yes := pos r ((score_iff test hh i _ r).mp good).2.2
    exact ⟨eq yes ▸ good,(both.mp yes).2⟩
  rintro ⟨hit,allowed⟩
  have yes := pos t ((score_iff test hh i _ t).mp hit).2.2
  rw [eq (both.mpr ⟨yes,allowed⟩)]
  exact hit

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
