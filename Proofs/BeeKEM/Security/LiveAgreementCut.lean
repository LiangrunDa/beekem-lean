module

public import Proofs.BeeKEM.Security.LiveAgreementTickets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}
    {pre tail : List (Frame U Ω P n)} {p v : Frame U Ω P n}

def tip (last : Backend U Ω P) : List (Frame U Ω P n) → State U Ω P
  | [] => last.1.1
  | p :: _ => p.before.1.1

def point (G : Machine U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (A : Game.Player U (Response U P n)) (tail : List (Frame U Ω P n)) : State U Ω P :=
  tip (G.finalState A k w ω) tail

theorem tip_frames : tip (G.finish k ω w j st a) (frames G k ω w j st a) = st.1.1 := by
  cases a <;> rfl

theorem after_frames (part : frames G k ω w j st a = pre ++ v :: tail) :
    tip (G.finish k ω w j st a) tail = v.answer.state.1.1 := by
  induction pre generalizing a st j with
  | nil =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.nil_append] at part
      rw [← (List.cons.inj part).2,← (List.cons.inj part).1]
      exact tip_frames
  | cons p pre ih =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.cons_append] at part
      rw [Game.finish]
      exact ih (List.cons.inj part).2

theorem point_after (part : journal G k ω w A = pre ++ v :: tail) :
    point G k ω w A tail = v.answer.state.1.1 :=
  after_frames (j := 0) (st := (G.init k ω).1) (a := A (G.init k ω).2) part

structure Prefix (D : Data U Ω P n) (s t : State U Ω P) (pre : List (Frame U Ω P n)) : Prop where
  progress : D.Progress s t
  later : ∀ p ∈ pre, D.Progress p.answer.state.1.1 t
  origin : ∀ i ∈ (D.sample t).seen, i ∈ (D.sample s).seen ∨ ∃ p ∈ pre, Emitted i p.answer.reply
  labels : ∀ x, minted t x = minted s x ∪ ledger x pre

theorem prefix_frames (part : frames (D.derived f).game k ω w j st a = pre ++ tail) :
    Prefix D st.1.1 (tip ((D.derived f).game.finish k ω w j st a) tail) pre := by
  induction pre generalizing st j a with
  | nil =>
    rw [List.nil_append] at part
    rw [← part,tip_frames]
    exact ⟨Data.Progress.refl _ _,fun _ mem ↦ (List.not_mem_nil mem).elim,fun _ old ↦ .inl old,
      fun _ ↦ (Finset.union_empty _).symm⟩
  | cons p pre ih =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.cons_append] at part
      have rest := ih (List.cons.inj part).2
      obtain rfl := (List.cons.inj part).1
      have move := Data.step_progress (via_call (D := D) (f := f) (k := k)
        (ω := ω) (st := st) r (w j))
      refine ⟨move.trans rest.progress,?_,?_,?_⟩
      · intro v mem
        rcases List.mem_cons.mp mem with eq | seen
        · subst v
          exact rest.progress
        exact rest.later _ seen
      · intro i seen
        rcases rest.origin i seen with old | ⟨v,mem,emitted⟩
        · rcases call_accounted (D := D) (f := f) (k := k) (ω := ω) (st := st)
            r (w j) i old with earlier | sent
          · exact .inl earlier
          exact .inr ⟨_,List.mem_cons_self,sent⟩
        exact .inr ⟨v,List.mem_cons_of_mem _ mem,emitted⟩
      intro x
      refine (rest.labels x).trans ?_
      rw [ledger_cons,← Finset.union_assoc,minted_call]

theorem prefix_state (part : journal (D.derived f).game k ω w A = pre ++ tail) :
    Prefix D ⟨ω.1,none⟩ (point (D.derived f).game k ω w A tail) pre :=
  prefix_frames (j := 0) (st := ((D.derived f).game.init k ω).1)
    (a := A ((D.derived f).game.init k ω).2) part

theorem prefix_entries (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g) (x : U) :
    g.whole.net.issued (g.inbox x) x = localLedger x (g.inbox x) pre :=
  trim present x (((prefix_state part).labels x).trans (Finset.empty_union _))

theorem prefix_source (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (seen : i ∈ (D.sample (point (D.derived f).game k ω w A tail)).seen) :
    ∃ p ∈ pre, Emitted i p.answer.reply :=
  ((prefix_state part).origin i seen).resolve_left (Finset.notMem_empty _)

theorem local_bound {b : Nat} (limit : Game.QueryBound A b)
    (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g) (x : U) :
    (g.whole.net.issued (g.inbox x) x).card ≤ b := by
  rw [prefix_entries part present x,localLedger]
  refine (Finset.card_le_card Finset.inter_subset_left).trans ((ledger_length _ _).trans ?_)
  have len := limit.length (D.derived f).game k w ω
  rw [← journal_log,part,List.length_map,List.length_append] at len
  exact (Nat.le_add_right _ _).trans len

theorem Follows.finish (ok : Follows D f G k ω w y j st a) :
    AtState D k (G.finish k ω w j st a).1.1 y := by
  induction a generalizing st j with
  | stop => exact ok
  | ask r next ih =>
    rw [Follows] at ok
    exact ih _ ok.2

theorem Sound.at_point (ok : Sound D f G k ω w A)
    (part : journal G k ω w A = pre ++ tail) :
    AtState D k (point G k ω w A tail) (D.sample (G.finalState A k w ω).1.1) := by
  cases tail with
  | nil =>
    exact Follows.finish (j := 0) (st := (G.init k ω).1) (a := A (G.init k ω).2) ok.all
  | cons v tail =>
    have mem : v ∈ journal G k ω w A := part.symm ▸ List.mem_append_right _ List.mem_cons_self
    exact (ok.visit mem).start

end Proofs.BeeKEM.Security.Live.Agreement
