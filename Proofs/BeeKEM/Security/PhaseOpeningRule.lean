module

public import Proofs.BeeKEM.Security.PhaseOpeningCoverage
public import Proofs.BeeKEM.Security.CommonPackSyntaxTree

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

def Later (x : U) (d : Option Nat) (b : U) (s : View) : Prop :=
  b ≠ x ∨ ∃ e, d = some e ∧ e ∈ s

structure Tracks (x : U) (d : Option Nat) (g : DAG) (qs : List (Query U)) : Prop where
  issued : ∀ e, d = some e → 0 < e ∧ Query.update x e ∈ qs
  prior : ∀ j, 0 < j → ∀ b, Query.update b j ∈ qs → x ≠ b → ∃ e, d = some e ∧ e ∈ g.past j
  signs : Archive.EnrollOrder qs
  receipts : ∀ a c i, Query.challenge a c i ∈ qs → 0 < i →
    ∀ b s, Query.compromise b s ∈ qs → Later x d b s → i ∈ s

theorem initial (x : U) (g : DAG) : Tracks x none g [] :=
  ⟨fun _ h ↦ by contradiction, fun _ _ _ h ↦ by contradiction,
    fun _ _ _ _ h ↦ by contradiction, fun _ _ _ h ↦ by contradiction⟩

variable [DecidableEq U]

def move (x : U) (d : Option Nat) (r : Query U) (flag : Bool) : Option Nat :=
  match d, r with
  | none, .update a i => if flag && decide (a = x ∧ 0 < i) then some i else none
  | _, _ => d

theorem chose (x : U) (d : Option Nat) (r : Query U) (flag : Bool) :
    move x d r flag = d ∨
    ∃ e, d = none ∧ move x d r flag = some e ∧ 0 < e ∧ r = .update x e := by
  rcases d with _ | e
  · cases r with
    | update a i =>
      by_cases h : flag = true ∧ a = x ∧ 0 < i
      · exact .inr ⟨i,rfl,by simp [move,h],h.2.2,by rw [h.2.1]⟩
      · left
        simp only [move, Bool.and_eq_true, decide_eq_true_eq, ite_eq_right h]
    | _ => exact .inl rfl
  exact .inl rfl

def later (x : U) (d : Option Nat) (b : U) (s : View) : Bool :=
  decide (b ≠ x) || d.any (· ∈ s)

theorem later_iff : later u d y s = true ↔ Later u d y s := by
  cases d <;> simp [later, Later]

def sender (x : U) (d : Option Nat) (g : DAG) : Query U → Bool
  | .update b i => decide (i = 0 ∨ x = b) || d.any (· ∈ g.past i)
  | _ => true

theorem sender_ok (ok : sender u d g r = true) (eq : r = .update y j₀)
    (pos : 0 < j₀) (ne : u ≠ y) : ∃ e, d = some e ∧ e ∈ g.past j₀ := by
  subst r
  cases d <;> simp [sender, pos.ne', ne] at ok ⊢
  exact ok

def pair (x : U) (d : Option Nat) : Query U → Query U → Bool
  | .add _ b i, .update a j => decide (i = 0 ∨ j = 0 ∨ a ≠ b)
  | .challenge _ _ i, .compromise b s | .compromise b s, .challenge _ _ i =>
    !later x d b s || decide (i = 0 ∨ i ∈ s)
  | _, _ => true

def allows (x : U) (d : Option Nat) (g : DAG) (qs : List (Query U)) (r : Query U) : Bool :=
  sender x d g r && qs.all (pair x d r)

theorem allows_sign {a : U}
    (ok : allows u d g log (.add a y e) = true) (pos : 0 < j₀)
    (old : Query.update y j₀ ∈ log) : e = 0 := by
  rw [allows,Bool.and_eq_true,List.all_eq_true] at ok
  have hit := ok.2 _ old
  simpa [pair, pos.ne'] using hit

theorem allows_read {a : U}
    (ok : allows u d g log (.challenge a c e) = true) (pos : 0 < e)
    (old : Query.compromise y s ∈ log) (need : Later u d y s) : e ∈ s := by
  rw [allows,Bool.and_eq_true,List.all_eq_true] at ok
  have hit := ok.2 _ old
  simpa [pair,later_iff.mpr need,pos.ne'] using hit

theorem allows_leak {a : U}
    (ok : allows u d g log (.compromise y s) = true) (pos : 0 < e)
    (old : Query.challenge a c e ∈ log) (need : Later u d y s) : e ∈ s := by
  rw [allows,Bool.and_eq_true,List.all_eq_true] at ok
  have hit := ok.2 _ old
  simpa [pair,later_iff.mpr need,pos.ne'] using hit

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
