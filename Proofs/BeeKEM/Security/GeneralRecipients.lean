module

public import Proofs.BeeKEM.Security.GeneralPositions

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t l r : Tree U P} {p : P.PK} {v : Version P}
  {w vs : List (Version P)} {K : Keys P} {τ : Tape P} {reg : P.PK → Prop}
  {N : Network U P} {all : View} {ops : Nat → Action U P} {i : Nat}

def BelowRoot (p : P.PK) : Tree U P → Prop
  | .node l r _ => Stored p l ∨ Stored p r
  | _ => False

theorem BelowRoot.stored (h : BelowRoot p t) : Stored p t := by
  cases t with
  | node => exact .inr h
  | _ => contradiction

theorem BelowRoot.not_group {group : P.PK → Prop} (h : BelowRoot p t)
    (position : NoRootBelow group t) : ¬ group p := by
  intro hg
  cases t with
  | node => exact (not_or.mpr (position p hg)) h
  | _ => contradiction

theorem outer_recipient {m : Plan P} {d : Nat}
    (top : l.root = some m.path.top) (src : reg p ∨ Internal vs p)
    (dummy : ¬ (reg (τ.dummy d) ∨ Internal vs (τ.dummy d)))
    (hp : p ∈ (m.outer K τ d r.resolve).recipients) : p ∈ l.resolve ++ r.resolve := by
  have h : p = m.path.top ∨ p ∈ Version.targets (τ.dummy d) r.resolve := by
    simpa [Plan.outer, Version.recipients, Version.wrap, Function.comp_def] using hp
  rw [Tree.resolve_of_root top, List.singleton_append, List.mem_cons]
  rcases h with he | hm
  · exact .inl he
  · by_cases empty : r.resolve = []
    · have eq : p = τ.dummy d := by simpa [Version.targets, empty] using hm
      exact (dummy (eq ▸ src)).elim
    · exact .inr (by simpa [Version.targets, empty] using hm)

variable [DecidableEq U] {u : U}

theorem Provenance.stored (h : Provenance N all t) (hs : Stored p t) :
    Internal (broadcasts N all) p := by
  induction t with
  | node a b w ia ib =>
    rcases hs with ⟨v, hv, he⟩ | hl | hr
    · exact ⟨v, h.2.2 v hv, he⟩
    · exact ia h.1 hl
    · exact ib h.2.1 hr
  | _ => contradiction

def Recipient (p : P.PK) (t : Tree U P) : Prop :=
  (∃ x, t.key x = some p) ∨ BelowRoot p t

namespace Recipient

private theorem lift_left (h : (∃ x, l.key x = some p) ∨ Stored p l) :
    Recipient p (.node l r w) := by
  rcases h with ⟨x, hx⟩ | hs
  · exact .inl ⟨x, by simp [Tree.key, hx]⟩
  · exact .inr (.inl hs)

private theorem lift_right (apart : l.Apart r) (h : (∃ x, r.key x = some p) ∨ Stored p r) :
    Recipient p (.node l r w) := by
  rcases h with ⟨x, hx⟩ | hs
  · have hl := (apart x).resolve_right (by simp [hx])
    exact .inl ⟨x, by simp [Tree.key, hl, hx]⟩
  · exact .inr (.inr hs)

private theorem resolve (uniq : t.Unique) (hp : p ∈ t.resolve) :
    (∃ x, t.key x = some p) ∨ Stored p t := by
  induction t with
  | leaf x k =>
    obtain rfl := List.mem_singleton.mp hp
    exact .inl ⟨x, by simp [Tree.key]⟩
  | node a b w ia ib =>
    have sub (hm : p ∈ a.resolve ++ b.resolve) : Recipient p (.node a b w) := by
      rcases List.mem_append.mp hm with ha | hb
      · exact lift_left (ia uniq.1 ha)
      · exact lift_right uniq.2.2 (ib uniq.2.1 hb)
    match w with
    | [v] => exact .inr (.inl ⟨v, List.mem_singleton_self _, (List.mem_singleton.mp hp).symm⟩)
    | [] | _ :: _ :: _ => exact (sub hp).imp_right BelowRoot.stored
  | _ => contradiction

private theorem children (uniq : (l.node r w).Unique) (hp : p ∈ l.resolve ++ r.resolve) :
    Recipient p (.node l r w) := by
  rcases List.mem_append.mp hp with hl | hr
  · exact lift_left (resolve uniq.1 hl)
  · exact lift_right uniq.2.2 (resolve uniq.2.1 hr)

theorem plan (perfect : t.Perfect) (uniq : t.Unique) (mem : t.Member u)
    (src : reg p ∨ Internal vs p)
    (dummy : ∀ d, 0 < d → d ≤ t.depth → ¬ (reg (τ.dummy d) ∨ Internal vs (τ.dummy d)))
    (hv : v ∈ (t.plan K u τ).path.layers) (hp : p ∈ v.recipients) :
    Recipient p (t.update K u τ) := by
  induction t with
  | node a b w ia ib =>
    obtain ⟨q, hq⟩ := mem
    have fresh := dummy (a.depth + 1) (Nat.succ_pos _) (Nat.le_refl _)
    have dst := Tree.unique_install uniq u (t := a.node b w) ((a.node b w).plan K u τ).path
    rw [Tree.plan] at hv
    rw [Tree.update]
    rw [Tree.plan, Tree.install] at dst ⊢
    cases ha : a.key u with
    | none =>
      have hb : b.key u = some q := by simpa [Tree.key, ha] using hq
      have hm : b.Member u := ⟨q, hb⟩
      simp only [ha, hb, reduceCtorEq, ↓reduceIte] at hv dst ⊢
      rcases List.mem_cons.mp hv with rfl | sub
      · have top : (b.update K u τ).root = some (b.plan K u τ).path.top := by
          rw [Tree.plan_top, Tree.root_update hm]
        have cover := outer_recipient (r := a) (K := K) top src fresh hp
        apply children dst
        exact List.mem_append.mpr (List.mem_append.mp cover).symm
      · have child := ib perfect.2.1 uniq.2.1 hm
          (fun d hd hd' ↦ dummy d hd (by rw [Tree.depth, perfect.2.2]; omega)) sub
        exact lift_right dst.2.2 (child.imp_right BelowRoot.stored)
    | some z =>
      have hm : a.Member u := ⟨z, ha⟩
      simp only [ha, reduceCtorEq, ↓reduceIte] at hv dst ⊢
      rcases List.mem_cons.mp hv with rfl | sub
      · have top : (a.update K u τ).root = some (a.plan K u τ).path.top := by
          rw [Tree.plan_top, Tree.root_update hm]
        exact children dst (outer_recipient (r := b) (K := K) top src fresh hp)
      · have child := ia perfect.1 uniq.1 hm
          (fun d hd hd' ↦ dummy d hd (Nat.le_succ_of_le hd')) sub
        exact lift_left (child.imp_right BelowRoot.stored)
  | _ => contradiction

theorem broadcast (honest : N.Honest K ops all) (fresh : Fresh N ops all)
    (hi : i ∈ all) (past : N.dag.past i ⊆ all) (hv : v ∈ (N.msg i).versions)
    (hp : p ∈ v.recipients) (src : Registered N all p ∨ Internal (broadcasts N all) p) :
    N.isUpdate i = true ∧ Recipient p (N.materialize (N.dag.atEvent i)) := by
  obtain ⟨enabled, send⟩ := honest i hi
  cases ha : ops i with
  | update x τ =>
    rw [ha] at send enabled
    rw [send] at hv
    refine ⟨by rw [Network.isUpdate, send, Action.send], ?_⟩
    rw [Network.at_event, send, Action.apply_send]
    exact plan (materialize_fits _ _).perfect (materialize_indexed honest past).unique
      enabled src (fresh.spare hi x τ ha) hv hp
  | _ => simp [send, ha, Action.send, Message.versions] at hv

end Recipient
end Proofs.BeeKEM.Security
