module

public import Proofs.BeeKEM.Security.GeneralRosterPeers
public import Proofs.BeeKEM.Security.GeneralSelectRequiredMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {b : User m} {i j : Slot q}

def RosterInitial (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) : Prop :=
  RequiresInitial g qs i b ∧ Roster.source g qs (i.val+1) b = some none

def RosterRow (g : DAG) (qs : List (Query (User m))) (i j : Slot q) : Prop :=
  ∃ a b, Query.update a (i.val+1) ∈ qs ∧ b ≠ a ∧ j.val+1 ∈ g.past (i.val+1) ∧
    Query.update b (j.val+1) ∈ qs ∧ Archive.LastRotation g qs (i.val+1) b (j.val+1) ∧
      Roster.source g qs (i.val+1) b = some (some (j.val+1))

def Mask.Rostered (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ i, M.row i = true →
    (∀ b, RosterInitial g qs i b → M.initial b = true) ∧
    (∀ j, RosterRow g qs i j → M.row j = true)

theorem RosterRow.required (edge : RosterRow g qs i j) : RequiresRow g qs i j := by
  obtain ⟨a, b, up, ne, prev, rot, last, _⟩ := edge
  exact ⟨a, b, up, ne, prev, rot, last⟩

theorem RosterRow.before (edge : RosterRow g qs i j) :
    j.val+1 ∈ g.past (i.val+1) := edge.required.before

theorem RosterRow.lt (edge : RosterRow g qs i j) : j < i := edge.required.lt

theorem Mask.Required.rostered (required : M.Required g qs) : M.Rostered g qs :=
  fun i mark ↦ ⟨fun b h ↦ (required i mark).1 b h.1,
    fun j edge ↦ (required i mark).2 j edge.required⟩

namespace Scan

def rosterLeaf (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) : Bool :=
  needsLeaf g qs i b && decide (Roster.source g qs (i.val+1) b = some none)

theorem rosterLeaf_iff : rosterLeaf g qs i b = true ↔ RosterInitial g qs i b := by
  rw [rosterLeaf, Bool.and_eq_true, needsLeaf_iff, decide_eq_true_eq, RosterInitial]

def rosterRow (g : DAG) (qs : List (Query (User m))) (i j : Slot q) : Bool :=
  (List.finRange (m+1)).any fun a ↦ (List.finRange (m+1)).any fun b ↦
    decide ((a,i.val+1) ∈ updates qs ∧ b ≠ a ∧ j.val+1 ∈ g.past (i.val+1) ∧
      (b,j.val+1) ∈ updates qs ∧ latest g qs (i.val+1) b (j.val+1) = true ∧
      Roster.source g qs (i.val+1) b = some (some (j.val+1)))

theorem rosterRow_iff : rosterRow g qs i j = true ↔ RosterRow g qs i j := by
  simp only [rosterRow, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    mem_updates, latest_iff, RosterRow]

def rostered (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  (List.finRange (q+1)).all fun i ↦ decide (M.row i = true →
    (List.finRange (m+1)).all (fun b ↦ decide (rosterLeaf g qs i b = true → M.initial b = true))
      = true ∧
    (List.finRange (q+1)).all (fun j ↦ decide (rosterRow g qs i j = true → M.row j = true))
      = true)

theorem rostered_iff : rostered M g qs = true ↔ M.Rostered g qs := by
  simp only [rostered, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    rosterLeaf_iff, rosterRow_iff, Mask.Rostered]

def rosterRule (k : Nat) : Rule m q :=
  fun i M g qs ↦ rostered M g qs && timed M g qs k (i.val+1)

theorem rosterRule_iff :
    rosterRule k i M g qs = true ↔ M.Rostered g qs ∧ M.Timed g qs k (i.val+1) := by
  rw [rosterRule, Bool.and_eq_true, rostered_iff, timed_iff]

end Scan
end Proofs.BeeKEM.Security.Live.Wide.Select
