module

public import Proofs.BeeKEM.Security.LiveSeriesShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite}

def Source (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK) (N : Network Bool P)
    (s : View) (u : Bool) (p : P.PK) : Prop :=
  p = initial u ∨ ∃ j ∈ s, 2 ≤ j ∧ (N.msg j).Rotates u ∧ p = leaf u j

structure Ledger (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK) (N : Network Bool P)
    (s : View) : Prop where
  creator : N.creator = false
  firstKey : N.initial = initial false
  invited : 1 ∈ s
  first : N.dag.past 1 = ∅
  invitation : N.msg 1 = .add true (initial true)
  updates : ∀ i ∈ s, i ≠ 1 → 1 ∈ N.dag.past i ∧
    ∃ u path old, N.msg i = .update u path old ∧ path.personal = leaf u i

variable {initial : Bool → P.PK} {leaf : Bool → Nat → P.PK} {N : Network Bool P}
  {s v : View}

theorem Source.mono (sub : s ⊆ v) (u : Bool) (p : P.PK)
    (source : Source initial leaf N s u p) : Source initial leaf N v u p :=
  source.imp_right fun ⟨j, hj, data⟩ ↦ ⟨j, sub hj, data⟩

namespace Ledger

variable (h : Ledger initial leaf N s)
include h

theorem restrict (sub : v ⊆ s) (prev : 1 ∈ v) : Ledger initial leaf N v :=
  ⟨h.creator, h.firstKey, prev, h.first, h.invitation, fun i hi ↦ h.updates i (sub hi)⟩

theorem rotation {i : Nat} (hi : i ∈ s) (ne : i ≠ 1) :
    Rotation (Source initial leaf N s) (N.msg i) := by
  obtain ⟨past, u, path, ds, msg, key⟩ := h.updates i hi ne
  rw [msg, Rotation]
  exact .inr ⟨i, hi, N.dag.ranked past, by rw [msg]; rfl, key⟩

theorem base : N.materialize {1} = layout (initial false) (initial true) [] [] := by
  have eq : N.dag.atEvent 1 = {1} := by rw [DAG.atEvent, h.first]; rfl
  rw [← eq, Network.at_event, h.first, Network.start, h.creator, h.firstKey, h.invitation]
  rfl

theorem cut_after (more : s ≠ {1}) : 1 < N.dag.cut s := by
  have nonempty : (s.erase 1).Nonempty := by
    by_contra empty
    apply more
    ext i
    rw [Finset.mem_singleton]
    exact ⟨fun hi ↦ by
      by_contra ne
      exact empty ⟨i, Finset.mem_erase.mpr ⟨ne, hi⟩⟩, fun eq ↦ eq.symm ▸ h.invited⟩
  let j := (s.erase 1).min' nonempty
  have hj : j ∈ s.erase 1 := Finset.min'_mem _ _
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
  have gt : 1 < j := N.dag.ranked (h.updates j mem ne).1
  have cut : j ∈ N.dag.cuts s := by
    apply Finset.mem_filter.mpr
    refine ⟨mem, ?_⟩
    intro a ha b hb lo le
    have eq : a = 1 := by
      by_contra neA
      exact lo.not_ge (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨neA, ha⟩))
    rw [eq]
    exact (h.updates b hb (gt.trans_le le).ne').1
  rw [DAG.cut, dite_eq_left (show s.Nonempty from ⟨1, h.invited⟩)]
  exact gt.trans_le (Finset.le_max' _ _ cut)

theorem materialize : Labeled (Source initial leaf N s) (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = {1}
    · subst s
      rw [h.base]
      refine ⟨⟨_, _, [], [], rfl⟩, ?_⟩
      intro u p key
      left
      cases u
      · exact (Option.some.inj (show some (initial false) = some p from key)).symm
      · exact (Option.some.inj (show some (initial true) = some p from key)).symm
    · have pos : s.Nonempty := ⟨1, h.invited⟩
      have cut := h.cut_after eq
      have first : 1 ∈ N.dag.prior s := Finset.mem_filter.mpr ⟨h.invited, cut⟩
      have sub := N.dag.prior_lt pos
      have earlier := ih _ sub (h.restrict sub.1 first)
      have prev := earlier.mono (Source.mono sub.1)
      have block : ∀ i ∈ N.dag.batch s, Rotation (Source initial leaf N s) (N.msg i) := by
        intro i hi
        obtain ⟨mem, hi⟩ := Finset.mem_filter.mp hi
        exact h.rotation mem (cut.trans_le hi).ne'
      rw [Network.materialize, dite_eq_left pos]
      dsimp only
      split
      · apply prev.apply
        have hit : N.dag.cut s ∈ s := (Finset.mem_filter.mp (N.dag.cut_mem pos)).1
        exact block _ (Finset.mem_filter.mpr ⟨s.max'_mem pos, Finset.le_max' _ _ hit⟩)
      · apply prev.merge
        intro m hm
        obtain ⟨i, hi, rfl⟩ := N.mem_payload.mp hm
        exact block i hi

end Ledger

def Known (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK)
    (u : Bool) (i : Nat) (q : P.PK) : Prop :=
  q = initial u ∨ ∃ j, 2 ≤ j ∧ j < i ∧ q = leaf u j

def roots (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK)
    (p : Public.Root Bool P) : Prop :=
  2 ≤ p.op ∧ Shape p.tree ∧
    ∃ q, p.tree.key (!p.author) = some q ∧ Known initial leaf (!p.author) p.op q

theorem Source.known {i : Nat} {u : Bool} {q : P.PK}
    (source : Source initial leaf N s u q) (prior : ∀ j ∈ s, j < i) :
    Known initial leaf u i q :=
  source.imp_right fun ⟨j, hj, le, _, eq⟩ ↦ ⟨j, le, prior j hj, eq⟩

end Proofs.BeeKEM.Security.Live.Series
