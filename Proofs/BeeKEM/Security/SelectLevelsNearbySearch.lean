module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyDeck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

open Cost (Tick ViewBound scanBound scan_poly)
open Select.Meter.Log (records extract extract_value extractBound extract_steps extract_poly)
open Select.Meter (first first_steps first_value Classifier)

namespace Deck

variable {L : Nat} (C : Deck m q h L) (hh : 0 < h) (k R : Nat) (i : Slot q)
    (t : Transcript (User m))

def qualifies (a : Fin L) : Prop :=
  (edits i t (C.base a) (C.profile i a)).card ≤ R ∧
    (C.profile i a).Admitted hh k t (Evidence.separate m q h)

def test (data : Fin 1 → Fin L → Bool) (a : Fin L) : Tick Bool :=
  (Biased.budget (different (C.base a) (C.profile i a)) R i t).both ⟨data 0 a,2⟩

def pick (data : Fin 1 → Fin L → Bool) : Tick (Option (Fin L)) :=
  let run := Select.Meter.first (C.test R i t data) (List.finRange L)
  ⟨run.value,run.steps + 4*L + 2⟩

def lookup : Tick (Option (Fin L)) :=
  let start := anchor t.log
  if start.value ≤ q+1 then
    let data := extract t.log
    let all := matrix hh k (C.profile i) (Mixed.models m q h) t data.value
    let use := C.pick R i t all.value
    ⟨use.value,start.steps + 3 + (data.steps + all.steps + use.steps + 3)⟩
  else ⟨none,start.steps + 3⟩

local notation "cached" =>
  matrix hh k (profile C i) (Mixed.models m q h) t (records t.log)

theorem test_iff (a : Fin L) :
    (C.test R i t (cached).value a).value = true ↔ C.qualifies hh k R i t a := by
  simp only [test,Tick.both_true,Biased.budget_value,decide_eq_true_eq,matrix_iff,qualifies]
  rfl

theorem lookup_value (ok : (anchor t.log).value ≤ q+1) :
    (C.lookup hh k R i t).value =
      (List.finRange L).find? fun a ↦ (C.test R i t (cached).value a).value := by
  simp only [lookup,ok,ite_true,extract_value,pick,first_value]

theorem some_iff (ok : (anchor t.log).value ≤ q+1) :
    (C.lookup hh k R i t).value.isSome = true ↔ ∃ a, C.qualifies hh k R i t a := by
  simp only [C.lookup_value hh k R i t ok,List.find?_isSome,List.mem_finRange,true_and,test_iff]

theorem sound (ok : (anchor t.log).value ≤ q+1) {a : Fin L}
    (eq : (C.lookup hh k R i t).value = some a) : C.qualifies hh k R i t a := by
  rw [C.lookup_value hh k R i t ok] at eq
  have hit := List.find?_some eq
  exact (C.test_iff hh k R i t a).mp hit

end Deck

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
