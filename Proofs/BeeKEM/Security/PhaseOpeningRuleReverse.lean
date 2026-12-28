module

public import Proofs.BeeKEM.Security.PhaseOpeningRuleCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace PublicRule

open Wide.Select.Common.Pack

variable {U : Type} {d : Option Nat} {u y : U} {r z : Query U}
    {log : List (Query U)} {j₀ : Nat} {flag : Bool}

variable [DecidableEq U] {tail : List (Query U)}

def isUpdate (x : U) (e : Nat) : Query U → Bool
  | .update a i => decide (a = x ∧ i = e)
  | _ => false

theorem isUpdate_iff : isUpdate u e r = true ↔ Query.update u e = r := by
  cases r <;> simp [isUpdate]
  exact and_congr eq_comm eq_comm

theorem any_update : log.any (isUpdate u e) = true ↔ Query.update u e ∈ log := by
  simp [List.any_eq_true,isUpdate_iff]

def active (x : U) (d : Option Nat) (log : List (Query U)) : Option Nat :=
  d.filter fun e ↦ log.any (isUpdate x e)

theorem active_iff : active u d log = some e ↔ d = some e ∧ Query.update u e ∈ log := by
  cases d with
  | none => simp [active]
  | some n =>
    simp only [active,Option.filter]
    split
    · rename_i h
      simp only [Option.some.injEq]
      exact ⟨fun eq ↦ ⟨eq,eq ▸ any_update.mp h⟩,And.left⟩
    · rename_i h
      exact ⟨fun p ↦ by contradiction,fun ⟨eq,v⟩ ↦ (h (any_update.mpr ((Option.some.inj eq).symm ▸ v))).elim⟩

theorem active_later (h : Later u (active u d log) y s) : Later u d y s := by
  rcases h with diff | ⟨e,act,seen⟩
  · exact .inl diff
  · exact .inr ⟨e,(active_iff.mp act).1,seen⟩

theorem active_step (u : U) (d : Option Nat) (log : List (Query U)) (r : Query U)
    (pos : ∀ e, d = some e → 0 < e) :
    active u d (log ++ [r]) = active u d log ∨
    (active u d (log ++ [r]) = move u (active u d log) r true ∧
      move u (active u d log) r true ≠ active u d log) := by
  rcases d with _ | e
  · exact .inl rfl
  have yes := pos e rfl
  by_cases prev : Query.update u e ∈ log
  · exact .inl ((active_iff.mpr ⟨rfl,List.mem_append_left _ prev⟩).trans
      (active_iff.mpr ⟨rfl,prev⟩).symm)
  by_cases eq : Query.update u e = r
  · subst r
    right
    simp [active, Option.filter, move,isUpdate_iff,prev,yes]
  left
  simp [active, Option.filter,isUpdate_iff,prev,eq]

omit [DecidableEq U] in
theorem previous {a : U} (order : Serial 1 (log ++ r :: tail))
    (mem : Query.update a e ∈ log ++ r :: tail) (pos : 0 < e)
    (lt : e < issued r) : Query.update a e ∈ log := by
  rcases List.mem_append.mp mem with old | rest
  · exact old
  rw [List.append_cons] at order
  obtain ⟨c,_,le,gt⟩ := Passing.separate order
  have cut := le r (by simp)
  rcases List.mem_cons.mp rest with same | after
  · subst r
    exact (lt.ne rfl).elim
  exact ((gt _ after pos).not_ge (lt.le.trans cut)).elim

theorem Tracks.sender (h : Tracks u d g (log ++ r :: tail))
    (order : Serial 1 (log ++ r :: tail)) : sender u (active u d log) g r = true := by
  cases r with
  | update b i =>
    by_cases exempt : i = 0 ∨ u = b
    · simp [PublicRule.sender,exempt]
    obtain ⟨pos,ne⟩ := not_or.mp exempt
    obtain ⟨e,eq,seen⟩ := h.prior i (Nat.pos_of_ne_zero pos) b (by simp) ne
    have first := h.issued e eq
    have past := previous order first.2 first.1 (g.ranked seen)
    have known : active u d log = some e := active_iff.mpr ⟨eq,past⟩
    simp [PublicRule.sender, known, seen]
  | _ => rfl

theorem Tracks.pair (h : Tracks u d g (log ++ r :: tail))
    (order : Serial 1 (log ++ r :: tail)) (old : z ∈ log) :
    pair u (active u d log) r z = true := by
  have mem : z ∈ log ++ r :: tail := List.mem_append_left _ old
  have current : r ∈ log ++ r :: tail := List.mem_append_right _ List.mem_cons_self
  cases r <;> cases z <;> try rfl
  · rename_i a b i y j
    by_cases exempt : i = 0 ∨ j = 0 ∨ y ≠ b
    · exact decide_eq_true exempt
    simp only [not_or,not_not] at exempt
    obtain ⟨hi,hj,rfl⟩ := exempt
    obtain ⟨c,_,le,gt⟩ := Passing.separate order
    have earlier : j ≤ c := le _ old
    have late : c < i := gt _ List.mem_cons_self (Nat.pos_of_ne_zero hi)
    exact ((h.signs _ _ _ _ current mem (Nat.pos_of_ne_zero hj)).not_ge
      (earlier.trans late.le)).elim
  · rename_i a ctr i b s
    by_cases need : Later u (active u d log) b s
    · by_cases pos : 0 < i
      · have seen := h.receipts a ctr i current pos b s mem (active_later need)
        simp [PublicRule.pair,seen]
      simp [PublicRule.pair,Nat.eq_zero_of_not_pos pos]
    simp [PublicRule.pair,show later u (active u d log) b s = false by
      exact Bool.eq_false_iff.mpr (mt later_iff.mp need)]
  · rename_i b s a ctr i
    by_cases need : Later u (active u d log) b s
    · by_cases pos : 0 < i
      · have seen := h.receipts a ctr i mem pos b s current (active_later need)
        simp [PublicRule.pair,seen]
      simp [PublicRule.pair,Nat.eq_zero_of_not_pos pos]
    simp [PublicRule.pair,show later u (active u d log) b s = false by
      exact Bool.eq_false_iff.mpr (mt later_iff.mp need)]

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
