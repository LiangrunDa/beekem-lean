module

public import Proofs.BeeKEM.Security.GeneralSeriesIndices

@[expose] public section

namespace Proofs.BeeKEM.Security

open SingleChallenge IdealSecret

variable {P : Suite} {Ω : Type} {n q : Nat}

namespace Controller.Numbered

variable {U S R : Type} [DecidableEq U] {D : Controller U Ω S R P n}
    {rank : S → Nat} (h : D.Numbered rank)
include h

theorem finish_rank (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Controller.State U S × Nat) {a : Strategy U (Controller.Reply n R)}
    (bound : a.Within q) :
    rank (D.source.game.finish k ω w j st a).1.1 ≤ rank st.1.1 + q := by
  induction a generalizing j st q with
  | stop => exact Nat.le_add_right _ _
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      let v := if r.cost = 0 then none else some (w j)
      let ans := D.source.game.call k ω st r v
      have step : rank ans.state.1.1 ≤ rank st.1.1 + 1 := by
        unfold ans
        generalize v = bit
        cases r with
        | challenge | reveal => rcases bit with _ | (_ | _) <;> exact Nat.le_succ _
        | _ => rcases bit with _ | (_ | _) <;> exact h.grow k ω.1 st.1.1 _ (by simp) (by simp)
      refine (ih ans.reply (j + r.cost) ans.state (bound ans.reply)).trans ?_
      omega

theorem operation_le {A : Game.Player U (Controller.Reply n R)}
    (bound : Game.QueryBound A q) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) :
    ∀ i ∈ (D.final A k w ω).seen, i ≤ q := by
  intro i hi
  let start := D.source.game.init k ω
  have endBound := h.finish_rank k ω w 0 start.1 (bound start.2)
  have small : rank start.1.1.1 ≤ 1 := h.initial k ω.1
  have lt := (h.present _ _ hi).2.trans_le endBound
  omega

end Controller.Numbered

namespace Live.Series

variable {initial : Bool → P.PK} {leaf : Bool → Nat → P.PK} {N : Network Bool P}
  {s v : View} {x : Bool} {idx i j : Nat} {p : P.PK}

def issueNumber (x : Bool) (j : Nat) : Nat :=
  if j = 0 then (if x then 2 else 0) else j + 1

def entryNumber (idx : Nat) : Nat := if idx ≤ 2 then 0 else idx - 1

def Registered (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK)
    (N : Network Bool P) (s : View) (x : Bool) (i : Nat) (p : P.PK) : Prop :=
  (i = 0 ∧ p = initial x) ∨
    (i ∈ s ∧ 2 ≤ i ∧ (N.msg i).Rotates x ∧ p = leaf x i)

theorem Ledger.register (h : Ledger initial leaf N s) (sub : v ⊆ s)
    (issued : idx ∈ N.issued v x) (key : N.personal x idx = some p) :
    idx = issueNumber x (entryNumber idx) ∧
      Registered initial leaf N v x (entryNumber idx) p := by
  cases idx with
  | zero =>
    rw [Network.personal, h.creator, h.firstKey] at key
    split at key
    · rename_i self
      subst x
      exact ⟨rfl, .inl ⟨rfl, (Option.some.inj key).symm⟩⟩
    · contradiction
  | succ j =>
    have hj := (issued_succ_iff.mp issued).1
    by_cases first : j = 1
    · subst j
      rw [Network.personal, h.invitation, Message.fresh, Option.bind_some] at key
      split at key
      · rename_i self
        change true = x at self
        subst x
        exact ⟨rfl, .inl ⟨rfl, (Option.some.inj key).symm⟩⟩
      · contradiction
    obtain ⟨past, u, path, ds, up, new⟩ := h.updates j (sub hj) first
    have lo : 2 ≤ j := N.dag.ranked past
    rw [Network.personal, up, Message.fresh, Option.bind_some] at key
    split at key
    · rename_i self
      change u = x at self
      subst u
      have eq : entryNumber (j + 1) = j := by unfold entryNumber; split <;> omega
      rw [eq]
      exact ⟨by simp [issueNumber, show j ≠ 0 by omega],
        .inr ⟨hj, lo, by rw [up]; rfl, (Option.some.inj key).symm.trans new⟩⟩
    · contradiction

theorem Registered.bound (h : Registered initial leaf N s x i p) (limit : ∀ j ∈ s, j ≤ q) :
    i ≤ q :=
  h.elim (fun first ↦ first.1.trans_le (Nat.zero_le _)) (fun rotation ↦ limit _ rotation.1)

theorem Registered.before (h : Registered initial leaf N (N.dag.past j) x i p) (pos : 0 < j) :
    i < j :=
  h.elim (fun first ↦ first.1.trans_lt pos) (fun rotation ↦ N.dag.ranked rotation.1)

theorem Registered.value (h : Registered initial leaf N s x i p) :
    p = if i = 0 then initial x else leaf x i := by
  rcases h with ⟨rfl, eq⟩ | ⟨_, lo, _, eq⟩
  · exact eq
  · rw [ite_eq_right (show i ≠ 0 by omega), eq]

theorem Registered.mono (h : Registered initial leaf N s x i p) (sub : s ⊆ v) :
    Registered initial leaf N v x i p :=
  h.imp_right fun ⟨mem, data⟩ ↦ ⟨sub mem, data⟩

end Live.Series
end Proofs.BeeKEM.Security
