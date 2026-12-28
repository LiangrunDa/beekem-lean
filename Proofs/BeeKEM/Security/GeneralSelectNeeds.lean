module

public import Proofs.BeeKEM.Security.GeneralSelectRequired

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Scan

variable {m q k : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {s : View} {b : User m} {i j : Slot q}

def creators {U : Type} (qs : List (Query U)) : List U :=
  qs.filterMap fun
    | .create a 0 => some a
    | _ => none

theorem mem_creators : b ∈ creators qs ↔ Query.create b 0 ∈ qs := by
  rw [creators, List.mem_filterMap]
  constructor
  · rintro ⟨r, mem, eq⟩
    cases r with
    | create a e =>
      cases e with
      | zero =>
        obtain rfl := Option.some.inj eq
        exact mem
      | succ => contradiction
    | _ => contradiction
  · exact fun h ↦ ⟨_, h, rfl⟩

def entered (qs : List (Query (User m))) (s : View) (b : User m) : Bool :=
  decide (b ∈ creators qs ∨ (added qs s b).Nonempty)

theorem entered_iff : entered qs s b = true ↔ Entered qs s b := by
  rw [entered, decide_eq_true_eq]
  simp only [mem_creators, Finset.Nonempty, mem_added, Entered]
def needsLeaf (g : DAG) (qs : List (Query (User m))) (i : Slot q) (b : User m) : Bool :=
  (List.finRange (m+1)).any fun a ↦ decide ((a,i.val+1) ∈ updates qs ∧ b ≠ a ∧
    entered qs (g.past (i.val+1)) b = true ∧ ¬ refreshed qs (g.past (i.val+1)) b = true)

theorem needsLeaf_iff : needsLeaf g qs i b = true ↔ RequiresInitial g qs i b := by
  simp only [needsLeaf, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    mem_updates, entered_iff, refreshed_iff, RequiresInitial, Renewed]

def needsRow (g : DAG) (qs : List (Query (User m))) (i j : Slot q) : Bool :=
  (List.finRange (m+1)).any fun a ↦ (List.finRange (m+1)).any fun b ↦
    decide ((a,i.val+1) ∈ updates qs ∧ b ≠ a ∧ j.val+1 ∈ g.past (i.val+1) ∧
      (b,j.val+1) ∈ updates qs ∧ latest g qs (i.val+1) b (j.val+1) = true)

theorem needsRow_iff : needsRow g qs i j = true ↔ RequiresRow g qs i j := by
  simp only [needsRow, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    mem_updates, latest_iff, RequiresRow]

def required (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  (List.finRange (q+1)).all fun i ↦ decide (M.row i = true →
    (List.finRange (m+1)).all (fun b ↦ decide (needsLeaf g qs i b = true → M.initial b = true))
      = true ∧
    (List.finRange (q+1)).all (fun j ↦ decide (needsRow g qs i j = true → M.row j = true))
      = true)

theorem required_iff : required M g qs = true ↔ M.Required g qs := by
  simp only [required, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    needsLeaf_iff, needsRow_iff, Mask.Required]

def requiredRule (k : Nat) : Rule m q :=
  fun i M g qs ↦ required M g qs && timed M g qs k (i.val+1)

theorem requiredRule_iff :
    requiredRule k i M g qs = true ↔ M.Required g qs ∧ M.Timed g qs k (i.val+1) := by
  rw [requiredRule, Bool.and_eq_true, required_iff, timed_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select.Scan
