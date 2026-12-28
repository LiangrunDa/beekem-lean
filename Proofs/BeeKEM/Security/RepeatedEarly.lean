module

public import Proofs.BeeKEM.Security.RepeatedOpen
public import Proofs.BeeKEM.Security.LiveSeriesEarly

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

def soleActive (q : Nat) (a : Bool) : Active q := fun _ u ↦ decide (u = a)

variable (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat) (x : Draw P q)
    {u : Bool} {tail : Fork.Tail P n}

theorem access_covered (scope : Series.PolicyOpen tail)
    (queries : Game.QueryBound (Series.player tail) (q+1))
    (sole : Sole u (Series.player tail))
    (access : ∀ i : Slot q, Series.Permits ((generate q K e).publicInputs x) k u (i.val+1) tail) :
    Covered K e k (Series.player tail) (soleActive q u) x := by
  intro i a
  simp only [soleActive, decide_eq_true_eq]
  split
  · rename_i eq
    subst a
    have many := Series.access_bounded (generate q K e) x k u (i.val+1) scope queries (access i)
    exact many.roots_mono fun _ h ↦ peer_mem K e x h
  · rename_i ne
    exact fun _ h ↦ ne ((generate q K e).sole_author k sole h)

theorem early_covered (early : Series.Early u tail)
    (queries : Game.QueryBound (Series.player tail) (q+1)) :
    Covered K e k (Series.player tail) (soleActive q u) x :=
  access_covered K e k x early.policy queries early.sole (fun _ ↦ early.permits _ _ _)

end Proofs.BeeKEM.Security.Live.Repeated
