module

public import Proofs.BeeKEM.Retention
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Proofs.BeeKEM.Security

inductive Query (U : Type) where
  | create (author : U) (op : Nat)
  | add (author target : U) (op : Nat)
  | remove (author target : U) (op : Nat)
  | update (author : U) (op : Nat)
  | challenge (id : U) (ctr op : Nat)
  | compromise (id : U) (seen : View)
  | reveal (id : U) (ctr : Nat)
  | deliver (id : U) (ctr : Nat) (recipient : U)

variable {U : Type}

def Query.qtoop : Query U → Option Nat
  | .create _ op | .add _ _ op | .remove _ _ op | .update _ op | .challenge _ _ op => some op
  | .compromise .. | .reveal .. | .deliver .. => none

def Query.isChallenge : Query U → Bool
  | .challenge .. => true
  | _ => false

def Query.isAdd : Query U → Bool
  | .add .. => true
  | _ => false

def challengeCount (qs : List (Query U)) : Nat := qs.countP Query.isChallenge

def addCount (qs : List (Query U)) : Nat := qs.countP Query.isAdd

@[simp] theorem challengeCount_nil : challengeCount ([] : List (Query U)) = 0 := rfl

@[simp] theorem addCount_nil : addCount ([] : List (Query U)) = 0 := rfl

def Concurrent (g : DAG) (i j : Nat) : Prop :=
  i ≠ j ∧ i ∉ g.past j ∧ j ∉ g.past i

def Head (g : DAG) (seen : View) (h : Nat) : Prop :=
  h ∈ seen ∧ ∀ j ∈ seen, h ∉ g.past j

def IsUpdate (qs : List (Query U)) (i : Nat) : Prop := ∃ u, Query.update u i ∈ qs

def LatestAt (g : DAG) (qs : List (Query U)) (seen : View) (h i : Nat) : Prop :=
  i ∈ seen ∧ i ∈ g.atEvent h ∧ IsUpdate qs i ∧
    ∀ j ∈ seen, j ∈ g.atEvent h → IsUpdate qs j → i ∉ g.past j

def ctou (g : DAG) (qs : List (Query U)) (seen : View) : Set Nat :=
  {i | ∃ h, Head g seen h ∧ LatestAt g qs seen h i}

structure UpdateChain (g : DAG) (qs : List (Query U)) (x : U) {κ : Nat} (f : Fin κ → Nat) :
    Prop where
  present : ∀ i, Query.update x (f i) ∈ qs
  ordered : ∀ {i j}, i < j → f i ∈ g.past (f j)

def FSU (g : DAG) (κ : Nat) (qs : List (Query U)) (c : Nat) (x : U) (o : Nat) : Prop :=
  ∃ (pos : 0 < κ) (f : Fin κ → Nat), UpdateChain g qs x f ∧
    c ∈ g.past (f ⟨0, pos⟩) ∧ f ⟨κ - 1, by omega⟩ ∈ g.atEvent o

def PCS (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) (o : Nat) : Prop :=
  ∃ i, Query.update x i ∈ qs ∧ o ∈ g.past i ∧ i ∈ g.atEvent c

def CFS (g : DAG) (κ : Nat) (qs : List (Query U)) (c : Nat) (x : U) (o : Nat) : Prop :=
  ∃ (pos : 0 < κ) (f : Fin κ → Nat), UpdateChain g qs x f ∧
    f ⟨κ - 1, by omega⟩ ∈ g.atEvent o ∧ Concurrent g c (f ⟨0, pos⟩) ∧ Concurrent g c o

def BeePred (g : DAG) (κ : Nat) (qs : List (Query U)) : Prop :=
  ∀ a n c, Query.challenge a n c ∈ qs →
    ∀ x s, Query.compromise x s ∈ qs → ∀ o ∈ ctou g qs s,
      FSU g κ qs c x o ∨ PCS g qs c x o ∨ CFS g κ qs c x o

@[simp] theorem beePred_nil (g : DAG) (κ : Nat) : BeePred g κ ([] : List (Query U)) := by
  simp [BeePred]

variable {g : DAG} {κ k : Nat} {qs : List (Query U)} {x : U} {s : View} {h i j o c : Nat}

theorem ctou_seen (hi : i ∈ ctou g qs s) : i ∈ s ∧ IsUpdate qs i := by
  obtain ⟨_, _, latest⟩ := hi
  exact ⟨latest.1, latest.2.2.1⟩

theorem before_of_before_at (hij : i ∈ g.past j) (hjo : j ∈ g.atEvent o) :
    i ∈ g.past o := by
  rcases Finset.mem_insert.mp hjo with rfl | h
  · exact hij
  · exact g.trans h hij

theorem latestAt_update (hs : h ∈ s) (hu : IsUpdate qs h) : LatestAt g qs s h i ↔ i = h := by
  constructor
  · intro hi
    exact (Finset.mem_insert.mp hi.2.1).resolve_right
      (hi.2.2.2 h hs (Finset.mem_insert_self _ _) hu)
  · rintro rfl
    refine ⟨hs, Finset.mem_insert_self _ _, hu, ?_⟩
    intro j _ hj _ hji
    exact g.not_past i (before_of_before_at hji hj)

theorem head_update_mem (hh : Head g s h) (hu : IsUpdate qs h) : h ∈ ctou g qs s :=
  ⟨h, hh, (latestAt_update hh.1 hu).mpr rfl⟩

theorem exists_latestAt (hh : Head g s h) (hi : i ∈ s) (hih : i ∈ g.atEvent h)
    (hu : IsUpdate qs i) : ∃ j ∈ ctou g qs s, i ∈ g.atEvent j ∧ LatestAt g qs s h j := by
  classical
  let choices := s.filter fun j ↦ j ∈ g.atEvent h ∧ IsUpdate qs j ∧ i ∈ g.atEvent j
  have someChoice : choices.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hi, hih, hu, Finset.mem_insert_self _ _⟩⟩
  let j := choices.max' someChoice
  have hj : j ∈ choices := choices.max'_mem someChoice
  obtain ⟨hjs, hjh, hju, hij⟩ := Finset.mem_filter.mp hj
  have latest : LatestAt g qs s h j := by
    refine ⟨hjs, hjh, hju, ?_⟩
    intro l hls hlh hlu hjl
    have hil := g.event_subset (g.event_closed l) (Finset.mem_insert_of_mem hjl) hij
    have hl : l ∈ choices := Finset.mem_filter.mpr ⟨hls, hlh, hlu, hil⟩
    exact (g.ranked hjl).not_ge (Finset.le_max' choices l hl)
  exact ⟨j, ⟨h, hh, latest⟩, hij, latest⟩

theorem ctou_covers (hi : i ∈ s) (hu : IsUpdate qs i) :
    ∃ j ∈ ctou g qs s, i ∈ g.atEvent j := by
  let above := s.filter fun h ↦ i ∈ g.atEvent h
  have ne : above.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, Finset.mem_insert_self _ _⟩⟩
  let h := above.max' ne
  have hh : h ∈ above := above.max'_mem ne
  obtain ⟨hs, hih⟩ := Finset.mem_filter.mp hh
  have head : Head g s h := by
    refine ⟨hs, fun j hj hhj ↦ ?_⟩
    have hij := g.event_subset (g.event_closed j) (Finset.mem_insert_of_mem hhj) hih
    have hj' : j ∈ above := Finset.mem_filter.mpr ⟨hj, hij⟩
    exact (g.ranked hhj).not_ge (Finset.le_max' above j hj')
  obtain ⟨j, hj, hij, _⟩ := exists_latestAt head hi hih hu
  exact ⟨j, hj, hij⟩

namespace UpdateChain

variable {f : Fin κ → Nat}

theorem strictMono (chain : UpdateChain g qs x f) : StrictMono f :=
  fun _ _ lt ↦ g.ranked (chain.ordered lt)

theorem restrict (chain : UpdateChain g qs x f) (le : k ≤ κ) :
    UpdateChain g qs x (fun i : Fin k ↦ f (Fin.castLE le i)) :=
  ⟨fun _ ↦ chain.present _, fun {_ _} lt ↦ chain.ordered lt⟩

theorem before_end (chain : UpdateChain g qs x f) (pos : 0 < κ)
    (last : f ⟨κ - 1, by omega⟩ ∈ g.atEvent o) (r : Fin κ) : f r ∈ g.atEvent o := by
  let z : Fin κ := ⟨κ - 1, by omega⟩
  have le : r ≤ z := by change r.val ≤ κ - 1; omega
  rcases le.eq_or_lt with eq | lt
  · exact eq.symm ▸ last
  · exact g.event_closed o _ last (chain.ordered lt)

end UpdateChain

theorem FSU.before (safe : FSU g κ qs c x o) : c ∈ g.past o := by
  obtain ⟨pos, f, chain, first, last⟩ := safe
  exact before_of_before_at first (chain.before_end pos last _)

theorem PCS.before (safe : PCS g qs c x o) : o ∈ g.past c := by
  obtain ⟨_, _, a, b⟩ := safe
  exact before_of_before_at a b

theorem CFS.concurrent (safe : CFS g κ qs c x o) : Concurrent g c o := by
  obtain ⟨_, _, _, _, _, hc⟩ := safe
  exact hc

theorem FSU.shorten (safe : FSU g κ qs c x o) (pos : 0 < k) (le : k ≤ κ) :
    FSU g k qs c x o := by
  obtain ⟨hκ, f, chain, first, last⟩ := safe
  exact ⟨pos, _, chain.restrict le, first, chain.before_end hκ last _⟩

theorem CFS.shorten (safe : CFS g κ qs c x o) (pos : 0 < k) (le : k ≤ κ) :
    CFS g k qs c x o := by
  obtain ⟨hκ, f, chain, last, first, concurrent⟩ := safe
  exact ⟨pos, _, chain.restrict le, chain.before_end hκ last _, first, concurrent⟩

theorem BeePred.shorten (safe : BeePred g κ qs) (pos : 0 < k) (le : k ≤ κ) :
    BeePred g k qs := by
  intro a n ch hc y seen hy comp ho
  rcases safe a n ch hc y seen hy comp ho with fsu | pcs | cfs
  · exact .inl (fsu.shorten pos le)
  · exact .inr (.inl pcs)
  · exact .inr (.inr (cfs.shorten pos le))

theorem BeePred.classify (safe : BeePred g κ qs) {a : U} {n : Nat}
    (hc : Query.challenge a n c ∈ qs) (hx : Query.compromise x s ∈ qs) (ho : o ∈ ctou g qs s) :
    (c ∈ g.past o ↔ FSU g κ qs c x o) ∧ (o ∈ g.past c ↔ PCS g qs c x o) ∧
      (Concurrent g c o ↔ CFS g κ qs c x o) ∧ c ≠ o := by
  have asym (h : c ∈ g.past o) (h' : o ∈ g.past c) := g.not_past c (g.trans h' h)
  rcases safe a n c hc x s hx o ho with fsu | pcs | cfs
  · have h := fsu.before
    exact ⟨⟨fun _ ↦ fsu, FSU.before⟩, ⟨fun h' ↦ (asym h h').elim, PCS.before⟩,
      ⟨fun h' ↦ (h'.2.1 h).elim, CFS.concurrent⟩, (g.ranked h).ne⟩
  · have h := pcs.before
    exact ⟨⟨fun h' ↦ (asym h' h).elim, FSU.before⟩, ⟨fun _ ↦ pcs, PCS.before⟩,
      ⟨fun h' ↦ (h'.2.2 h).elim, CFS.concurrent⟩, (g.ranked h).ne'⟩
  · have h := cfs.concurrent
    exact ⟨⟨fun h' ↦ (h.2.1 h').elim, FSU.before⟩, ⟨fun h' ↦ (h.2.2 h').elim, PCS.before⟩,
      ⟨fun _ ↦ cfs, CFS.concurrent⟩, h.1⟩

def OrderedRotations (g : DAG) (qs : List (Query U)) (x : U) : Prop :=
  ∀ i j, Query.update x i ∈ qs → Query.update x j ∈ qs →
    i ∈ g.atEvent j ∨ j ∈ g.atEvent i

noncomputable def rotations (qs : List (Query U)) (s : View) (x : U) : View := by
  classical
  exact s.filter fun j ↦ Query.update x j ∈ qs

@[simp] theorem mem_rotations :
    i ∈ rotations qs s x ↔ i ∈ s ∧ Query.update x i ∈ qs := by
  simp [rotations]

theorem before_of_at_before (hij : i ∈ g.atEvent j) (hjo : j ∈ g.past o) :
    i ∈ g.past o := by
  rcases Finset.mem_insert.mp hij with rfl | h
  · exact hjo
  · exact g.trans hjo h

theorem UpdateChain.many_after {f : Fin κ → Nat} (chain : UpdateChain g qs x f)
    (closed : g.Closed s) (ho : o ∈ s) (pos : 0 < κ)
    (last : f ⟨κ - 1, by omega⟩ ∈ g.atEvent o) (first : i ∈ g.past (f ⟨0, pos⟩)) :
    κ ≤ ((rotations qs s x).filter (i < ·)).card := by
  have sub : Finset.univ.image f ⊆ (rotations qs s x).filter (i < ·) := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    have hz := g.event_subset closed ho (chain.before_end pos last z)
    have hz' : f ⟨0, pos⟩ ∈ g.atEvent (f z) := by
      have h0 : (⟨0, pos⟩ : Fin κ) ≤ z := Nat.zero_le _
      rcases h0.eq_or_lt with eq | lt
      · rw [eq]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (chain.ordered lt)
    exact Finset.mem_filter.mpr ⟨mem_rotations.mpr ⟨hz, chain.present z⟩,
      g.ranked (before_of_before_at first hz')⟩
  simpa [Finset.card_image_of_injective _ chain.strictMono.injective] using Finset.card_le_card sub

theorem BeePred.rotation_separation (safe : BeePred g κ qs) {a : U} {n : Nat}
    (closed : g.Closed s) (ordered : OrderedRotations g qs x)
    (hc : Query.challenge a n c ∈ qs) (hx : Query.compromise x s ∈ qs)
    (recent : i ∈ ((rotations qs s x).sort (· ≥ ·)).take κ) (incl : i ∈ g.atEvent c) :
    ∃ j, Query.update x j ∈ qs ∧ i ∈ g.past j ∧ j ∈ g.atEvent c := by
  have hi : i ∈ rotations qs s x := (Finset.mem_sort _).mp (List.mem_of_mem_take recent)
  have small := (mem_newest hi).mp recent
  obtain ⟨his, hiu⟩ := mem_rotations.mp hi
  obtain ⟨z, hz, hiz⟩ := ctou_covers (g := g) his (show IsUpdate qs i from ⟨x, hiu⟩)
  have hzs := (ctou_seen hz).1
  rcases safe _ _ _ hc _ _ hx _ hz with fsu | pcs | cfs
  · obtain ⟨pos, f, chain, first, last⟩ := fsu
    exact (small.not_ge (chain.many_after closed hzs pos last
      (before_of_at_before incl first))).elim
  · obtain ⟨j, hu, hj, hjc⟩ := pcs
    exact ⟨j, hu, before_of_at_before hiz hj, hjc⟩
  · obtain ⟨pos, f, chain, last, first, _⟩ := cfs
    have no : f ⟨0, pos⟩ ∉ g.atEvent i := by
      intro h
      have hfc := g.event_subset (g.event_closed c) incl h
      exact (Finset.mem_insert.mp hfc).elim (Ne.symm first.1) first.2.2
    have h := (ordered _ _ hiu (chain.present ⟨0, pos⟩)).resolve_right no
    have earlier := (Finset.mem_insert.mp h).resolve_left fun e ↦
      no (Finset.mem_insert.mpr (.inl e.symm))
    exact (small.not_ge (chain.many_after closed hzs pos last earlier)).elim

end Proofs.BeeKEM.Security
