module

public import Proofs.BeeKEM.Security.SelectLevelsInstances

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (x : Draw P m q h) (p : ReadTree.Policy (Bits n))

def watched : Player P n m :=
  monitor M (table x) (book M.leaves x) (A (Derived.tags x))

theorem watched_positive :
    let D := generate m q h hh K e
    let t := Screen.view D f k (watched M A x) x p
    t.guess = true → t = Screen.view D f k (A (Derived.tags x)) x p := by
  intro D
  let B := A (Derived.tags x)
  let read := known (book M.leaves x)
  let gate := check M (table x)
  have first : Screen.view D f k (watched M A x) x p =
      Screen.view D f k (Screen.player read B) x p ∨
      (Screen.view D f k (watched M A x) x p).guess = false := by
    obtain ⟨y,left,right⟩ := Gate.simulate gate D f k (Screen.player read B) x p
    change Screen.view D f k (watched M A x) x p = _ at right
    rw [left,right]
    rcases Gate.aligned gate D k (x,y) (fun _ ↦ false) f (Screen.player read B) with
        ⟨eq,_⟩ | ⟨_,no⟩
    · exact .inl (congrArg Public.visible eq)
    · exact .inr no
  dsimp only
  intro hit
  have eq := first.resolve_right (fun no ↦ Bool.false_ne_true (no.symm.trans hit))
  rw [eq] at hit ⊢
  obtain ⟨y,left,right⟩ := Screen.simulate read D f k B x p
  rw [right] at hit
  change Screen.view D f k _ _ _ = Screen.view D f k B x p
  rw [right,left]
  apply congrArg Public.visible
  rw [D.adapt_run, D.adapt_run, Screen.adapt]
  rw [D.adapt_run, Screen.adapt] at hit
  have both := Screen.run read D k (x,y) (fun _ ↦ false) (D.adapt f k x (fun _ ↦ false) B)
  exact both.1 (by_contra fun bad ↦ Bool.false_ne_true ((both.2 bad).symm.trans hit))

variable {M hh K e f k A x p}
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include limit room in
theorem watched_of_valid {t : Transcript (User m)}
    (eq : Screen.view (generate m q h hh K e) f k (A (Derived.tags x)) x p = t)
    (hit : t.guess = true)
    (ok : (Evidence.observe k t (HeaderLog.equalities (table x))).Valid M) :
    Screen.view (generate m q h hh K e) f k (watched M A x) x p = t := by
  have ready : Ready M hh K e f (A (Derived.tags x)) k x (fun u ↦ u = t) := by
    intro y same
    have lim := limit (Derived.tags x)
    have valid := same.symm ▸ ok
    obtain ⟨src, free⟩ := (Evidence.actual_valid hh K e f k x y (fun _ ↦ false) _ lim room
      (HeaderLog.equalities_faithful (table x))).mp valid
    exact ⟨src.passed (allocated_derived hh K e f k x y _ _ lim room),
      listed_of_wallet _ hh K e f k x y _ _ lim free⟩
  exact (Gate.view_both_iff (check M (table x)) (known (book M.leaves x))
    (generate m q h hh K e) f k (A (Derived.tags x)) x (fun u ↦ u = t)
    (fun u same ↦ same ▸ hit) (fun y score ↦ (ready y score).1)
    (fun y score ↦ (ready y score).2) p).mp eq

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (M hh k A) (test : Transcript (User m) → Bool) (g : MapKey P n)
    (fill : P.SK) (pad : Bits n) (i : Slot q) (S : Sources P Unit)

include limit room in
theorem watched_first (go : Matches g e f) (v : Two.Consistent S K) (b : Bool) :
    let D := generate m q h hh K e
    (law (draws S m q h) (uniform n)).real
      (Position.stage (D.derivedView f (watched M A) k) (fun t ↦ test t = true)
        (FlexEnd.At.cut i b)) =
      prob M test hh g fill k A pad i b S 0 := by
  intro D
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have keep : MeasurePreserving (Prod.map (adjust M) id) ν ν :=
    (adjust_preserving M S h).prod (MeasurePreserving.id _)
  rw [first, ← keep.measureReal_preimage (Position.stage_past _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae (valid S m q h v)).mono fun ω ok ↦ ?_
  have eq : D.derivedView f (watched M A) k (adjust M ω.1) =
      firstTree M hh g fill k A pad ω.1 :=
    firstTree_eq M hh g fill k A pad go limit room ok
  change (test ((D.derivedView f (watched M A) k (adjust M ω.1)).eval _) = true) ↔ _
  rw [eq]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
