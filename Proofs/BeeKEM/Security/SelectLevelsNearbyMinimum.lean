module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyActive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

open Wallet (necessary)
open Lineage (plan Review)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

local notation "M₀" => plan q hh V (i.val+1)
local notation "review" => Review V (i.val+1) (Transcript.log Y) k

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

theorem required {M : Profile m q} (up : IsUpdate (tr).log (i.val+1))
    (src : M.Sources x (V)) (deep : h ≤ M.keep i) :
    active i (M₀) ⊆ active i M := by
  obtain ⟨inside,u,τ,sent⟩ := Lineage.update hh K e f k x y w B i up
  have alloc := allocated_derived hh K e f k x y w B limit room
  have full : h ≤ M.keep (Repeated.slot q (i.val+1)) := by rwa [slot_number]
  obtain ⟨ini,rows⟩ := Lineage.least alloc inside sent src (.of_injective inj) full
  exact active_mono ⟨ini,fun j on ↦ decide_eq_true
    ((of_decide_eq_true on : 0 < (M₀).keep j).trans_le (rows j))⟩

theorem inside_roster (up : IsUpdate (tr).log (i.val+1)) :
    active i (M₀) ⊆ necessary i (tr) := by
  let N := rosterLeast (tr).dag (tr).log i
  have src := Profile.rowsOf_sources (sources_of_roster N hh K e f k x y w B limit room
    (rosterLeast_rostered _ _ _))
  have deep : h ≤ (Profile.rowsOf h N).keep i := by
    have on : N.row i = true := rosterLeast_active ..
    simp [Profile.rowsOf,on]
  have sub := required hh K e f k i x y w B limit room inj up src deep
  simp only [active,Profile.leaves_rowsOf hh] at sub
  exact sub

theorem changes (up : IsUpdate (tr).log (i.val+1)) :
    edits i (tr) (blank m q h) (M₀) = active i (M₀) := by
  rw [edits_blank]
  exact inter_eq_right.mpr ((inside_roster hh K e f k i x y w B limit room inj up).trans
    (necessary_touched ..))

theorem minimum (up : IsUpdate (tr).log (i.val+1)) {M : Profile m q}
    (valid : (E).Valid M) (deep : M.keep i = h) :
    active i (M₀) ⊆ edits i (tr) (blank m q h) M := by
  rw [Evidence.byLog_eq inj] at valid
  have src := ((Evidence.actual_valid hh K e f k x y w B limit room
    (HeaderLog.equalities_faithful (table x))).mp valid).1
  rw [edits_blank]
  exact subset_inter ((inside_roster hh K e f k i x y w B limit room inj up).trans
    (necessary_touched ..)) (required hh K e f k i x y w B limit room inj up src deep.ge)

theorem full_iff_review (hit : Screen.Accept k i.val (tr)) :
    (E).optimal.keep i = h ↔ review := by
  rw [Evidence.byLog_eq inj]
  constructor
  · intro deep
    apply (Lineage.full_iff_review hh K e f k x y w B i limit room hit inj).mp
    apply (Lineage.full_iff_possible hh K e f k x y w B i limit room hit.2.2).mpr
    let obs := Evidence.observe k (tr) (HeaderLog.equalities (table x))
    refine ⟨obs.optimal,?_,?_⟩
    · rw [slot_number]
      exact deep.ge
    exact (Evidence.actual_valid hh K e f k x y w B limit room
      (HeaderLog.equalities_faithful (table x))).mp obs.optimal_valid
  exact fun ok ↦ Evidence.full_keep _ _
    (Lineage.full_of_review hh K e f k x y w B i limit room hit ok)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
