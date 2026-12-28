module

public import Proofs.BeeKEM.Security.GeneralRosterReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Roster

variable {U : Type} [DecidableEq U] {P : Suite} {g : DAG} {qs : List (Query U)}
  {y : Sample U P} {N : Network U P} {s b : View} {i idx : Nat}
  {t : Tree U P} {z : Tags U} {x : U} {p : P.PK}

def Key (N : Network U P) (s : View) (x : U) : Option Nat → Option P.PK → Prop
  | none, none => True
  | some n, some p => n ∈ N.issued s x ∧ N.personal x n = some p
  | _, _ => False

def Tied (N : Network U P) (s : View) (z : Tags U) (t : Tree U P) : Prop :=
  ∀ x, Key N s x (z x) (t.key x)

theorem Key.mono {e : Option Nat} {a : Option P.PK} (h : Key N s x e a) (sub : s ⊆ b) :
    Key N b x e a := by
  cases e <;> cases a <;> try contradiction
  · trivial
  · exact ⟨issued_subset N x sub h.1, h.2⟩

theorem Tied.none_iff (h : Tied N s z t) (x : U) : z x = none ↔ t.key x = none := by
  have ok := h x
  cases a : z x <;> cases b : t.key x <;> simp [a, b, Key] at ok ⊢

theorem Tied.label (h : Tied N s z t) (leaf : t.key x = some p) :
    ∃ n ∈ N.issued s x, N.personal x n = some p ∧ z x = some n := by
  have ok := h x
  rw [leaf] at ok
  cases eq : z x with
  | none => rw [eq] at ok; contradiction
  | some n =>
    rw [eq] at ok
    exact ⟨n, ok.1, ok.2, rfl⟩

theorem Key.fresh (N : Network U P) (s : View) (i : Nat)
    (fresh : (N.msg i).fresh = some (x,p)) : Key N (insert i s) x (some (i+1)) (some p) := by
  have key : N.personal x (i+1) = some p := by simp [Network.personal, fresh]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)), by simp [key]⟩, key⟩

theorem Tied.one (h : Tied y.net s z t) (log : Aligned y g qs) (hi : i ∈ y.seen) :
    Tied y.net (insert i s) (push qs z i) (Batch.applyOne t (y.net.msg i)) := by
  intro x
  have old := (h x).mono (Finset.subset_insert i s)
  have msg := (y.honest i hi).2
  have event := log.event hi
  cases act : y.ops i with
  | add a u p =>
    rw [act, Action.send] at msg
    rw [act, erase] at event
    rw [push, event, msg, Batch.applyOne]
    by_cases miss : t.key u = none
    · rw [ite_eq_left miss, Tree.key_add _ _ _ _ miss]
      by_cases eq : x = u
      · subst x
        simp only [(h.none_iff u).mpr miss, and_self, ↓reduceIte]
        exact Key.fresh _ _ _ (by rw [msg]; rfl)
      · simp only [eq, false_and, ↓reduceIte]
        exact old
    · have active : z u ≠ none := mt (h.none_iff u).mp miss
      simp only [miss, active, and_false, ↓reduceIte]
      exact old
  | remove a u =>
    rw [act, Action.send] at msg
    rw [act, erase] at event
    rw [push, event, msg, Batch.applyOne, Tree.key_remove]
    by_cases eq : x = u
    · simp [eq, Key]
    · simp only [eq, ↓reduceIte]
      exact old
  | update u τ =>
    rw [act, Action.send] at msg
    rw [act, erase] at event
    rw [push, event, msg, Batch.applyOne, Tree.key_splice]
    by_cases ok : x = u ∧ t.key u ≠ none
    · obtain ⟨rfl, present⟩ := ok
      have live : z x ≠ none := mt (h.none_iff x).mp present
      simp only [live, present, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact Key.fresh _ _ _ (by rw [msg]; rfl)
    · have missing : ¬ (x = u ∧ z u ≠ none) := fun he ↦ ok ⟨he.1, mt (h.none_iff u).mpr he.2⟩
      simp only [missing, ok, ↓reduceIte]
      exact old

theorem Tied.apply (h : Tied y.net (y.net.dag.past i) z (y.net.materialize (y.net.dag.past i)))
    (log : Aligned y g qs) (hi : i ∈ y.seen) :
    Tied y.net (y.net.dag.atEvent i) (push qs z i)
      ((y.net.msg i).apply (y.net.materialize (y.net.dag.past i))) := by
  intro x
  have actual := h.one log hi x
  obtain ⟨enabled, msg⟩ := y.honest i hi
  rw [msg, Action.one_eq enabled] at actual
  rw [msg]
  exact actual

theorem Tied.pass (h : Tied y.net s z t) (log : Aligned y g qs) (ids : List Nat)
    (part : ∀ i ∈ ids, i ∈ y.seen) :
    Tied y.net (s ∪ ids.toFinset) (Roster.pass qs z ids)
      (Batch.pass t (ids.map y.net.msg)) := by
  induction ids generalizing s z t with
  | nil =>
    rw [List.toFinset_nil, Finset.union_empty]
    exact h
  | cons i ids ih =>
    have sets : s ∪ (i :: ids).toFinset = insert i s ∪ ids.toFinset := by ext; simp
    rw [sets]
    exact ih (h.one log (part i List.mem_cons_self))
      (fun j hj ↦ part j (List.mem_cons_of_mem _ hj))

theorem Aligned.removed (log : Aligned y g qs) (ids : List Nat)
    (part : ∀ i ∈ ids, i ∈ y.seen) (x : U) :
    deleted qs ids x = true ↔ x ∈ (ids.map y.net.msg).filterMap Message.removed := by
  rw [deleted, List.any_eq_true, Batch.out_iff]
  have same (i : Nat) (mem : i ∈ ids) :
      (match eventAt qs i with
        | some (.remove _ b) => decide (x = b)
        | _ => false) = true ↔ (y.net.msg i).Removes x := by
    rw [log.event (part i mem), (y.honest i (part i mem)).2]
    cases y.ops i <;> simp [erase, Action.send, Message.Removes]
  constructor
  · rintro ⟨i, mem, removed⟩
    exact ⟨_, List.mem_map.mpr ⟨i, mem, rfl⟩, (same i mem).mp removed⟩
  · rintro ⟨m, hm, removed⟩
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hm
    exact ⟨i, mem, (same i mem).mpr removed⟩

theorem Tied.merge (h : Tied y.net (y.net.dag.prior s) z t) (log : Aligned y g qs)
    (sub : s ⊆ y.seen) :
    Tied y.net s (batch qs z (y.net.dag.batch s).sort) (Batch.merge t (y.net.payload s)) := by
  have part : ∀ i ∈ (y.net.dag.batch s).sort, i ∈ y.seen :=
    fun _ hi ↦ sub (y.net.dag.batch_sub _ ((Finset.mem_sort _).mp hi))
  have prev := h.pass log _ part
  rw [Finset.sort_toFinset, y.net.dag.partition] at prev
  intro x
  simp only [batch, Batch.key_merge, Network.payload, ← log.removed _ part x]
  split
  · trivial
  · exact prev x

end Proofs.BeeKEM.Security.Live.Roster
