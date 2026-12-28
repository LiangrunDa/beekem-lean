module

public import Proofs.BeeKEM.Security.PhaseOpeningSyntax
public import Proofs.BeeKEM.Security.GeneralCutReceipt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open IdealSecret SingleChallenge Archive

variable {U Ω : Type} {P : Suite} {n : Nat} {B : Archive.Book U} {u : U}

def restart (B : Archive.Book U) : Archive.Book U := {B with compromised := false}

def Resumes (u : U) (B : Archive.Book U) : Strategy U (Response U P n) → Prop
  | .stop b => b = false
  | .ask r next => ∀ y,
    (label r y = .update u ∧ Archive.Follows (restart (B.next r y)) (next y)) ∨
    ((∀ a, label r y ≠ .invite a) ∧ (∀ a, label r y = .compromise a → a = u) ∧
      Resumes u (B.next r y) (next y))

theorem label_relay (r : Request U) (y : Response U P n) (f : Nat → Bits n → Bits n)
    (b : Bool) (i : Nat) : label r (Public.relay f r b i y) = label r y := by
  cases r <;> rfl

variable [DecidableEq U]

theorem Resumes.redirect {a : Strategy U (Response U P n)} (ok : Resumes u B a)
    (I : Public.Inputs U P) (f : Nat → Bits n → Bits n) (k : Nat)
    (w : Nat → Bool) (st : Public.State U P) (j : Nat) :
    Resumes u B (Public.redirect I f k w st j a) := by
  induction a generalizing B st j with
  | stop => exact ok
  | ask r next ih =>
    rw [Public.redirect, Resumes]
    intro y
    have h := ok (Public.relay f r (w j) (I.plain k st r).op y)
    rw [label_relay,Book.next_relay] at h
    rcases h with ⟨yes,after⟩ | ⟨no,only,before⟩
    · exact .inl ⟨yes, after.redirect ..⟩
    · exact .inr ⟨no,only,ih _ before _ _⟩

structure Suffix (B : Archive.Book U) (st : State U Ω P)
    (log tail : List (Query U)) : Prop where
  noOld : ∀ a b i, Query.add a b i ∈ tail → b ∉ B.updated
  order : ∀ a b i l, Query.add a b i ∈ tail → Query.update b l ∈ log → 0 < l → i < l
  prior : ∀ a c i, (a,c) ∈ B.requested → st.index a c = some i →
    ∀ b s, Query.compromise b s ∈ tail → i ∈ s
  known : ∀ a c i, Query.challenge a c i ∈ log → 0 < i →
    ∀ b s, Query.compromise b s ∈ tail → i ∈ s

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Archive.Machine U Ω P)

theorem Suffix.endgame {a : Strategy U (Response U P n)}
    (ok : Archive.Follows (restart B) a) (valid : B.Valid st.1.1) :
    let log := (D.controller.source.game.execute k ω w j st a).log
    Suffix B st.1.1 log log := by
  obtain ⟨skip,_,ord⟩ := enroll_from D k ω w j st ok
  obtain ⟨_,first,last⟩ := covers_from D k ω w j st ok valid
  exact ⟨skip,ord,first,last⟩

theorem Suffix.step (r : Request U) {log tail : List (Query U)} :
    let ans := answerAt D k ω w j st r
    Suffix (B.next r ans.reply) ans.state.1.1 log tail →
      Suffix B st.1.1 (r.record ans :: log) tail := by
  intro ans past
  have progress := D.call_progress k ω st r (if r.cost = 0 then none else some (w j))
  refine ⟨fun a b i h old ↦ past.noOld a b i h (Book.keep_update old), ?_, ?_, ?_⟩
  · intro a b i l add up pos
    rcases List.mem_cons.mp up with head | after
    · exact (past.noOld a b i add (update_after (b := B) D k ω w j st head pos).2).elim
    · exact past.order a b i l add after pos
  · intro a c i asked idx
    exact past.prior a c i (Book.keep_request asked) (progress.stable _ _ _ idx)
  intro a c i challenge pos
  rcases List.mem_cons.mp challenge with head | after
  · obtain ⟨rfl,idx⟩ := challenge_result D k ω w j st head pos
    exact past.prior a c i List.mem_cons_self (progress.stable _ _ _ idx)
  · exact past.known a c i after pos

end Opening
end Proofs.BeeKEM.Security.Live.Phase
