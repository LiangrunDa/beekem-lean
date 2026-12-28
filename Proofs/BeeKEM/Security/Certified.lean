module

public import Proofs.BeeKEM.Flow

@[expose] public section

namespace Proofs.BeeKEM.Security

def Internal {P : Suite} (vs : List (Version P)) (p : P.PK) : Prop :=
  ∃ v ∈ vs, v.pk = p

def Certified {U : Type} {P : Suite} (registered : P.PK → Prop) (vs : List (Version P)) :
    Tree U P → Prop
  | .empty | .tomb _ => True
  | .leaf _ p => registered p
  | .node l r w => Certified registered vs l ∧ Certified registered vs r ∧
      ∀ v, w = [v] → v ∈ vs ∧
        ∀ p ∈ v.recipients, registered p ∨ Internal vs p → p ∈ l.resolve ++ r.resolve

namespace Certified

variable {U : Type} {P : Suite} {registered : P.PK → Prop} {vs : List (Version P)}
  {l r t : Tree U P} {pk : P.PK} {K : Keys P} {τ : Tape P}

theorem blank (hl : Certified registered vs l) (hr : Certified registered vs r) :
    Certified registered vs (.node l r []) := ⟨hl, hr, by simp⟩

theorem swap {w : List (Version P)} (h : Certified registered vs (.node l r w)) :
    Certified registered vs (.node r l w) := by
  refine ⟨h.2.1, h.1, fun v hv ↦ ⟨(h.2.2 v hv).1, fun p hp he ↦ ?_⟩⟩
  simpa [List.mem_append, or_comm] using (h.2.2 v hv).2 p hp he

theorem create (h : registered pk) (u : U) :
    Certified registered vs (Tree.createGroup u pk) := blank h (by trivial)

theorem vacant (n : Nat) : Certified registered vs (Tree.vacant (U := U) n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact blank ih ih

theorem grow (h : Certified registered vs t) : Certified registered vs t.grow := by
  unfold Tree.grow
  split
  · exact h
  · exact blank h (vacant _)

theorem fill (h : Certified registered vs t) (u : U) (hp : registered pk) :
    Certified registered vs (t.fill u pk) := by
  induction t with
  | empty => exact hp
  | node a b w ia ib =>
    rw [Tree.fill]
    split_ifs
    · exact blank h.1 (ib h.2.1)
    · exact blank (ia h.1) h.2.1
    · exact h
  | _ => exact h

theorem outer {m : Plan P} {d : Nat} (hl : Certified registered vs l)
    (hr : Certified registered vs r) (top : l.root = some m.path.top)
    (mem : m.outer K τ d r.resolve ∈ vs)
    (dummy : ¬ (registered (τ.dummy d) ∨ Internal vs (τ.dummy d))) :
    Certified registered vs (.node l r [m.outer K τ d r.resolve]) := by
  refine ⟨hl, hr, ?_⟩
  intro v hv
  cases hv
  refine ⟨mem, fun p hp he ↦ ?_⟩
  have h : p = m.path.top ∨ p ∈ Version.targets (τ.dummy d) r.resolve := by
    simpa [Plan.outer, Version.recipients, Version.wrap, Function.comp_def] using hp
  rw [Tree.resolve_of_root top, List.singleton_append, List.mem_cons]
  rcases h with h | h
  · exact .inl h
  · by_cases empty : r.resolve = []
    · have eq : p = τ.dummy d := by simpa [Version.targets, empty] using h
      exact (dummy (eq ▸ he)).elim
    · exact .inr (by simpa [Version.targets, empty] using h)

variable [DecidableEq U] {u : U} {a : Action U P}

theorem remove (h : Certified registered vs t) (u : U) :
    Certified registered vs (t.removeMember u) := by
  induction t with
  | leaf =>
    rw [Tree.removeMember]
    split
    · trivial
    · exact h
  | node a b w ia ib =>
    rw [Tree.removeMember]
    split
    · exact h
    · exact blank (ia h.1) (ib h.2.1)
  | _ => exact h

theorem update (h : Certified registered vs t) (enable : t.Member u)
    (personal : registered (τ.key 0)) (layers : ∀ v ∈ (t.plan K u τ).path.layers, v ∈ vs)
    (dummy : ∀ d, 0 < d → d ≤ t.depth → ¬ (registered (τ.dummy d) ∨ Internal vs (τ.dummy d)))
    (perfect : t.Perfect) : Certified registered vs (t.update K u τ) := by
  induction t with
  | empty | tomb => obtain ⟨_, he⟩ := enable; contradiction
  | leaf =>
    rw [Tree.update, Tree.install]
    split
    · exact personal
    · exact h
  | node a b w ia ib =>
    obtain ⟨p, hp⟩ := enable
    have fresh := dummy (a.depth + 1) (Nat.succ_pos _) (Nat.le_refl _)
    rw [Tree.plan] at layers
    rw [Tree.update, Tree.plan, Tree.install]
    cases ha : a.key u with
    | none =>
      have hb : b.key u = some p := by simpa [Tree.key, ha] using hp
      have hm : b.Member u := ⟨p, hb⟩
      simp only [ha, hb, reduceCtorEq, ↓reduceIte] at layers ⊢
      have top : (b.update K u τ).root = some (b.plan K u τ).path.top := by
        rw [Tree.plan_top, Tree.root_update hm]
      have sub := ib h.2.1 hm (fun v hv ↦ layers v (List.mem_cons_of_mem _ hv))
        (fun d hd hd' ↦ dummy d hd (by rw [Tree.depth, perfect.2.2]; omega)) perfect.2.1
      exact (outer sub h.1 top (layers _ (List.mem_cons_self ..)) fresh).swap
    | some q =>
      have hm : a.Member u := ⟨q, ha⟩
      simp only [ha, reduceCtorEq, ↓reduceIte] at layers ⊢
      have top : (a.update K u τ).root = some (a.plan K u τ).path.top := by
        rw [Tree.plan_top, Tree.root_update hm]
      have sub := ia h.1 hm (fun v hv ↦ layers v (List.mem_cons_of_mem _ hv))
        (fun d hd hd' ↦ dummy d hd (Nat.le_succ_of_le hd')) perfect.1
      exact outer sub h.2.1 top (layers _ (List.mem_cons_self ..)) fresh

theorem next (h : Certified registered vs t) (enable : a.Enabled t)
    (personal : ∀ x p, (a.send K t).fresh = some (x, p) → registered p)
    (layers : ∀ v ∈ (a.send K t).versions, v ∈ vs)
    (dummy : ∀ u τ, a = .update u τ → ∀ d, 0 < d → d ≤ t.depth →
      ¬ (registered (τ.dummy d) ∨ Internal vs (τ.dummy d)))
    (perfect : t.Perfect) : Certified registered vs (a.next K t) := by
  cases a with
  | add _ x p => exact (h.grow.fill x (personal x p rfl)).grow
  | remove => exact h.remove _
  | update u τ =>
    have hp : registered (τ.key 0) := personal u _ (by simp [Action.send, Message.fresh])
    exact h.update enable hp layers (dummy _ _ rfl) perfect

end Certified
end Proofs.BeeKEM.Security
