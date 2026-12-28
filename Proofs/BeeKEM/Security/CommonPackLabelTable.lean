module

public import Proofs.BeeKEM.Security.CommonPackLabeling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α : Type} {N m q B : Nat}

theorem demand_iff (S : Labeling α m q B) (i : Fin B) (s : Slot q)
    (xs : List (Query (User m))) :
    S.Demand i s xs ↔ ∃ a, S.group a = i ∧ S.view a s = xs ∧
      (Targets S.use (S.trace a).log s ∨ ∃ j, S.Demand (S.group a) j (S.view a j) ∧
        RosterRow (S.trace a).dag (S.trace a).log j s) := by
  constructor
  · intro h
    cases h with
    | target a s hit => exact ⟨a,rfl,rfl,.inl hit⟩
    | earlier a s j need edge => exact ⟨a,rfl,rfl,.inr ⟨j,need,edge⟩⟩
  rintro ⟨a,rfl,rfl,hit|⟨j,need,edge⟩⟩
  · exact .target a s hit
  exact .earlier a s j need edge

def sameQuery : Query (User m) → Query (User m) → Bool
  | .create a i, .create b j | .update a i, .update b j | .reveal a i, .reveal b j =>
      decide (a = b ∧ i = j)
  | .add a x i, .add b y j | .remove a x i, .remove b y j =>
      decide (a = b ∧ x = y ∧ i = j)
  | .challenge a c i, .challenge b d j => decide (a = b ∧ c = d ∧ i = j)
  | .deliver a c x, .deliver b d y => decide (a = b ∧ c = d ∧ x = y)
  | .compromise a x, .compromise b y => decide (a = b ∧ x = y)
  | _,_ => false

theorem sameQuery_iff (a b : Query (User m)) : sameQuery a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameQuery]

def sameLog : List (Query (User m)) → List (Query (User m)) → Bool
  | [],[] => true
  | a::xs,b::ys => sameQuery a b && sameLog xs ys
  | _,_ => false

theorem sameLog_iff (xs ys : List (Query (User m))) : sameLog xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sameLog]
  | cons a xs ih => cases ys <;> simp [sameLog,sameQuery_iff,ih]

abbrev Cells (N q : Nat) := Vector (Vector Bool (q+1)) N

variable (S : Labeling (Fin N) m q B)

def step (prev : Cells N q) (a : Fin N) (s : Slot q) : Bool :=
  (List.finRange N).any fun b ↦ decide (S.group b = S.group a) &&
    sameLog (S.view b s) (S.view a s) &&
      (target S.use (S.trace b).log s || (List.finRange (q+1)).any fun j ↦
        prev[b.val][j.val] && Scan.rosterRow (S.trace b).dag (S.trace b).log j s)

theorem step_iff (prev : Cells N q) (a : Fin N) (s : Slot q) :
    S.step prev a s = true ↔ ∃ b, S.group b = S.group a ∧ S.view b s = S.view a s ∧
      (Targets S.use (S.trace b).log s ∨ ∃ j : Slot q, prev[b.val][j.val] = true ∧
        RosterRow (S.trace b).dag (S.trace b).log j s) := by
  simp only [step,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,sameLog_iff,target_iff,Scan.rosterRow_iff,and_assoc]

def table : Nat → Cells N q
  | 0 => Vector.replicate N (Vector.replicate (q+1) false)
  | d+1 => let prev := table d; Vector.ofFn fun a ↦ Vector.ofFn (S.step prev a)

theorem table_iff (d : Nat) (a : Fin N) (s : Slot q) (enough : q+1 ≤ d+s.val) :
    (S.table d)[a.val][s.val] = true ↔ S.Demand (S.group a) s (S.view a s) := by
  induction d generalizing a s with
  | zero => have := s.isLt; omega
  | succ d ih =>
    rw [table,Vector.getElem_ofFn,Vector.getElem_ofFn,step_iff,demand_iff]
    refine exists_congr fun b ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      or_congr Iff.rfl (exists_congr fun j ↦ and_congr_left fun edge ↦ ?_)
    have lt : s.val < j.val := edge.lt
    exact ih b j (by omega)

theorem table_full (a : Fin N) (s : Slot q) :
    (S.table (q+1))[a.val][s.val] = true ↔ S.Demand (S.group a) s (S.view a s) :=
  S.table_iff _ a s (Nat.le_add_right _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
