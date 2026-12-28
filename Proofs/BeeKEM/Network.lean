module

public import Proofs.BeeKEM.Batch
public import Proofs.BeeKEM.Causality
public import Proofs.BeeKEM.Trace

@[expose] public section

namespace Proofs.BeeKEM

structure Network (U : Type) (P : Suite) where
  dag : DAG
  creator : U
  initial : P.PK
  msg : Nat → Message U P

namespace Network

variable {U : Type} {P : Suite} (N : Network U P)

def payload (s : View) : List (Message U P) := (N.dag.batch s).sort.map N.msg

theorem mem_payload {s : View} {m : Message U P} :
    m ∈ N.payload s ↔ ∃ i ∈ N.dag.batch s, N.msg i = m := by
  simp [payload]

variable [DecidableEq U]

def materialize (s : View) : Tree U P :=
  if hs : s.Nonempty then
    let t := materialize (N.dag.prior s)
    let i := s.max' hs
    if s = N.dag.atEvent i then (N.msg i).apply t else Batch.merge t (N.payload s)
  else .createGroup N.creator N.initial
termination_by s.card
decreasing_by exact Finset.card_lt_card (N.dag.prior_lt hs)

@[simp] theorem start : N.materialize ∅ = .createGroup N.creator N.initial := by
  rw [materialize]
  simp

def receive (inbox : List Nat) : Tree U P := N.materialize inbox.toFinset

theorem convergence {xs ys : List Nat} (same : ∀ i, i ∈ xs ↔ i ∈ ys) :
    N.receive xs = N.receive ys := by
  have e : xs.toFinset = ys.toFinset := by ext i; simp [same i]
  rw [receive, receive, e]

theorem at_event (i : Nat) :
    N.materialize (N.dag.atEvent i) = (N.msg i).apply (N.materialize (N.dag.past i)) := by
  have h : (N.dag.atEvent i).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  rw [materialize, dite_eq_left h]
  simp only [N.dag.max_event, N.dag.prior_event, ↓reduceIte]

variable {N} {s : View} {i : Nat} {K : Keys P} {ops : Nat → Action U P}

theorem at_fork (hf : N.dag.Fork s) :
    N.materialize s = Batch.merge (N.materialize (N.dag.prior s)) (N.payload s) := by
  rw [materialize, dite_eq_left hf.1]
  exact ite_eq_right (hf.2 _ (s.max'_mem hf.1))

theorem no_secret (K : Keys P) (hf : N.dag.Fork s) : (N.materialize s).secret K = none := by
  rw [at_fork hf, Batch.no_secret]

theorem fork_membership (hf : N.dag.Fork s) (x : U) :
    (N.materialize s).Member x ↔
      ((N.materialize (N.dag.prior s)).Member x ∨ ∃ j ∈ N.dag.batch s, (N.msg j).Adds x) ∧
      ¬ ∃ j ∈ N.dag.batch s, (N.msg j).Removes x := by
  rw [at_fork hf, Batch.membership]
  simp [payload]

def Honest (N : Network U P) (K : Keys P) (ops : Nat → Action U P) (s : View) : Prop :=
  ∀ i ∈ s, let t := N.materialize (N.dag.past i)
           (ops i).Enabled t ∧ N.msg i = (ops i).send K t

def Ok (N : Network U P) (K : Keys P) (ops : Nat → Action U P) (s : View) : Prop :=
  ∀ i ∈ s, (ops i).Ok K (N.materialize (N.dag.past i))

theorem wellFormed (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s) :
    (N.materialize s).WellFormed K := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have hw := ih _ (N.dag.prior_lt hs) (N.dag.prior_closed hc)
        (fun i hi ↦ hh i ((N.dag.prior_lt hs).1 hi))
        (fun i hi ↦ ho i ((N.dag.prior_lt hs).1 hi))
      rw [materialize, dite_eq_left hs]
      dsimp only
      split
      · rename_i he
        have heq : N.dag.prior s = N.dag.past (s.max' hs) :=
          (congrArg N.dag.prior he).trans (N.dag.prior_event _)
        rw [heq] at hw ⊢
        obtain ⟨hen, he'⟩ := hh _ (s.max'_mem hs)
        rw [he', Action.apply_send]
        exact Action.next_wellFormed hw hen (ho _ (s.max'_mem hs))
      · apply Batch.merge_wf hw
        intro m hm
        obtain ⟨i, hi, rfl⟩ := N.mem_payload.mp hm
        have his := N.dag.batch_sub s hi
        rw [(hh i his).2]
        exact Action.send_sound (ho i his)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, start]
      exact Tree.wellFormed_create _ _

theorem past_wf (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) : (N.materialize (N.dag.past i)).WellFormed K :=
  wellFormed (N.dag.past_closed i) (fun j hj ↦ hh j (hc _ hi hj))
    (fun j hj ↦ ho j (hc _ hi hj))

def historical (N : Network U P) (s : View) (i : Nat) : Tree U P :=
  N.materialize (s ∩ N.dag.atEvent i)

theorem historical_eq (hc : N.dag.Closed s) (hi : i ∈ s) :
    N.historical s i = (N.msg i).apply (N.materialize (N.dag.past i)) := by
  rw [historical, Finset.inter_eq_right.mpr (N.dag.event_subset hc hi), at_event]

theorem historical_next (hc : N.dag.Closed s) (hh : N.Honest K ops s) (hi : i ∈ s) :
    N.historical s i = (ops i).next K (N.materialize (N.dag.past i)) := by
  rw [historical_eq hc hi, (hh _ hi).2, Action.apply_send]

theorem historical_update (hc : N.dag.Closed s) (hh : N.Honest K ops s) (ho : N.Ok K ops s)
    (hi : i ∈ s) {u : U} {τ : Tape P} (hu : ops i = .update u τ) :
    let t := N.materialize (N.dag.past i)
    (N.historical s i).root = some (τ.key t.depth) ∧
      ∀ x, t.Member x → Access K (N.historical s i) x (K.sk (τ.key t.depth)) := by
  have hen := (hh _ hi).1
  have ok := ho _ hi
  rw [historical_next hc hh hi, hu]
  rw [hu] at hen ok
  let t := N.materialize (N.dag.past i)
  have h : t.Member u := hen
  have hw := (past_wf hc hh ho hi).rotate h (τ := τ) ok
  refine ⟨Tree.root_update h, fun x hx ↦ ?_⟩
  have mem : (t.update K u τ).Member x :=
    (Action.membership (K := K) hen x).mpr ⟨.inl hx, by simp [Action.Removes]⟩
  obtain ⟨p, hp⟩ := mem
  exact ⟨p, hp, (Tree.decrypt_correct hw.valid hp).trans (Action.secret_next hen)⟩

end Network
end Proofs.BeeKEM
