module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileValid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}

theorem limit_not_many (pos : 0 < D.card) (j : Slot q) :
    let E := Evidence.byLog q h k t
    ¬ Many D fun x ↦ E.limit j (center h D F) < E.limit j (F x) := by
  intro E many
  obtain ⟨x,_,high⟩ := many.some pos
  let l : Fin h := ⟨_,high.trans_le (E.limit_ok j (F x)).1⟩
  have yes : E.Allows j (center h D F) (l.val+1) := by
    refine test (y := focus j l) pos (many.mono fun u _ bigger ↦ ?_)
    exact (E.limit_ok j (F u)).2.mono bigger ⟨fun _ ↦ id,fun _ _ ↦ min_le_left ..⟩ le_rfl
  exact Nat.not_succ_le_self _ (Evidence.le_limit yes l.isLt)

theorem roof_not_many (pos : 0 < D.card) (a : Coord m q) :
    let E := Evidence.byLog q h k t
    ¬ Many D fun x ↦ level (roof E (center h D F)) a < level (roof E (F x)) a := by
  cases a with
  | inr j => exact limit_not_many pos j
  | inl u =>
    intro E big
    obtain ⟨x,_,bad⟩ := big.some pos
    exact lt_irrefl _ bad

variable [Fintype X]

noncomputable def gate (E : Evidence m q h) (D : Finset X) (F : X → Profile m q)
    (a : Coord m q) : Finset X :=
  univ.filter fun x ↦ level (roof E (F x)) a ≤ level (roof E (center h D F)) a

theorem mem_gate {x : X} :
    x ∈ gate E D F a ↔ level (roof E (F x)) a ≤ level (roof E (center h D F)) a :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem often (pos : 0 < D.card) (a : Coord m q) :
    D.card ≤ 8 * (D.filter fun x ↦ x ∈ gate (Evidence.byLog q h k t) D F a).card :=
  often_of_not_many (roof_not_many (k := k) (t := t) (h := h) (F := F) pos a)
    fun _ _ no ↦ mem_gate.mpr (not_lt.mp no)

theorem forced {x : X} (ok : Good E i (F x)) (act : x ∈ gate E D F a) :
    level (F x) a ≤ level (roof E (center h D F)) a :=
  (Retention.level_le (RowBox.lower_le ok) a).trans (mem_gate.mp act)

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
