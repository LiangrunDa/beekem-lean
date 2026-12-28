module

public import Proofs.BeeKEM.Security.SelectLevelsConeLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

namespace Stamp

variable (s : Stamp m)

def before (j : Nat) : View := ((s j).map Prod.fst).getD ∅

def graph : DAG where
  past j := (before s j).filter fun u ↦ u < j ∧ before s u ⊆ before s j
  ranked mem := (mem_filter.mp mem).2.1
  trans mem := by
    obtain ⟨_,lt,sub⟩ := mem_filter.mp mem
    intro a ma
    obtain ⟨mem,low,le⟩ := mem_filter.mp ma
    exact mem_filter.mpr ⟨sub mem,low.trans lt,le.trans sub⟩

def act (j : Nat) : Roster.Event (User m) := ((s j).bind Prod.snd).getD (.remove 0 0)

def query (j : Nat) : Query (User m) :=
  match act s j with
  | .add a b => .add a b j
  | .remove a b => .remove a b j
  | .update a => .update a j

def trace (c : Nat) : Transcript (User m) :=
  ⟨graph s, (c :: List.range (c+1)).map (query s), false, false⟩

theorem item (j : Nat) : Roster.item (query s j) = some (j,act s j) := by
  unfold query
  cases act s j <;> rfl

theorem events (c : Nat) : Roster.events (trace s c).log =
    (c :: List.range (c+1)).map (fun j ↦ (j,act s j)) := by
  simp only [trace,Roster.events,List.filterMap_map]
  exact List.filterMap_eq_map_iff_forall_eq_some.mpr fun j _ ↦ item s j

theorem event (le : j ≤ c) : Roster.eventAt (trace s c).log j = some (act s j) := by
  unfold Roster.eventAt
  rw [events]
  generalize ha : c :: List.range (c+1) = l
  have yes : j ∈ l := ha ▸ List.mem_cons_of_mem _ (List.mem_range.mpr (Nat.lt_succ_of_le le))
  clear ha
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases eq : x = j
    · simp [eq]
    simpa [eq] using ih ((List.mem_cons.mp yes).resolve_left (Ne.symm eq))

end Stamp

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone
