module

public import Proofs.BeeKEM.Security.SelectLevelsMiss

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (G : Groups m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

abbrev Trial (P : Suite) (n m q h : Nat) := Coins (Draw P m q h) (Bits n)

def scores (r : Fin L) (b : Bool) : Set (Trial P n m q h) :=
  Position.stage ((generate m q h hh K e).derivedView f (fun x ↦ A (Derived.tags x)) k)
    (accept G.part k i r) (FlexEnd.At.cut i b)

def retained (r : Fin L) (b : Bool) : Set (Trial P n m q h) :=
  Position.stage ((generate m q h hh K e).derivedView f (watched (G.profile r) A) k)
    (accept G.part k i r) (FlexEnd.At.cut i b)

def missing (r : Fin L) (b : Bool) : Set (Trial P n m q h) :=
  G.scores hh K e f k A i r b \ G.retained hh K e f k A i r b

def missed (b : Bool) : Set (Trial P n m q h) :=
  ⋃ r, G.missing hh K e f k A i r b

def outcome (b : Bool) (w : Trial P n m q h) : Transcript (User m) :=
  Screen.view (generate m q h hh K e) f k (A (Derived.tags w.1)) w.1
    (ReadTree.cut (FlexEnd.At.cut i b) w.2)

def defect (b : Bool) : Set (Trial P n m q h) :=
  {w | let t := outcome hh K e f k A i b w
       Screen.Accept k i.val t ∧
        ¬ (Evidence.observe k t (HeaderLog.equalities (table w.1))).Valid (G.profile (G.part i t))}

theorem retained_subset (r : Fin L) (b : Bool) :
    G.retained hh K e f k A i r b ⊆ G.scores hh K e f k A i r b := by
  intro w hit
  let D := generate m q h hh K e
  let p := ReadTree.cut (FlexEnd.At.cut i b) w.2
  change accept G.part k i r (Screen.view D f k (watched (G.profile r) A w.1) w.1 p) at hit
  rw [watched_positive _ hh K e f k A w.1 p hit.1.1.2] at hit
  exact hit

theorem missing_disjoint (b : Bool) :
    Pairwise (fun r s ↦ Disjoint (G.missing hh K e f k A i r b) (G.missing hh K e f k A i s b)) :=
  fun _ _ ne ↦ Set.disjoint_left.mpr fun _ left right ↦ ne (left.1.2.symm.trans right.1.2)

variable {G hh K e f k A i}
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include limit room in
theorem missed_subset (b : Bool) : G.missed hh K e f k A i b ⊆ G.defect hh K e f k A i b := by
  intro w miss
  obtain ⟨r,hit,no⟩ := Set.mem_iUnion.mp miss
  let t := outcome hh K e f k A i b w
  change accept G.part k i r t at hit
  refine ⟨hit.1, fun ok ↦ no ?_⟩
  change (Evidence.observe k t _).Valid (G.profile (G.part i t)) at ok
  rw [hit.2] at ok
  let p := ReadTree.cut (FlexEnd.At.cut i b) w.2
  have eq := watched_of_valid (p := p) (x := w.1) (hh := hh) (K := K) (e := e) (f := f)
    limit room (t := t) rfl hit.1.1.2 ok
  change accept G.part k i r (Screen.view _ f k (watched _ A w.1) w.1 p)
  rw [eq]
  exact hit

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (G hh K e f k A i) (S : Sources P Unit)

noncomputable def missedRate (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real (G.missed hh K e f k A i b)

noncomputable def defectRate (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real (G.defect hh K e f k A i b)

section Measurable
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem retained_measurable (r : Fin L) (b : Bool) :
    MeasurableSet (G.retained hh K e f k A i r b) :=
  (Position.stage_past _ _ _).measurableSet

theorem missing_measurable (r : Fin L) (b : Bool) :
    MeasurableSet (G.missing hh K e f k A i r b) :=
  (Position.stage_past _ _ _).measurableSet.diff (G.retained_measurable hh K e f k A i r b)

theorem missed_sum (b : Bool) :
    G.missedRate hh K e f k A i S b =
      ∑ r, (law (draws S m q h) (uniform n)).real (G.missing hh K e f k A i r b) :=
  measureReal_iUnion_fintype (G.missing_disjoint hh K e f k A i b)
    (fun r ↦ G.missing_measurable hh K e f k A i r b)

end Measurable

variable {G hh K e f k A i S}

include limit room in
theorem missed_le (b : Bool) : G.missedRate hh K e f k A i S b ≤ G.defectRate hh K e f k A i S b :=
  measureReal_mono (missed_subset limit room b)

include limit room in
theorem missed_diff_le :
    |diff (G.missedRate hh K e f k A i S)| ≤
      max (G.defectRate hh K e f k A i S true) (G.defectRate hh K e f k A i S false) := by
  have le := missed_le (G := G) (hh := hh) (K := K) (e := e) (f := f) (k := k) (i := i)
    (S := S) limit room
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans
    ((le true).trans (le_max_left _ _)), (sub_le_self _ measureReal_nonneg).trans
    ((le false).trans (le_max_right _ _))⟩

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
