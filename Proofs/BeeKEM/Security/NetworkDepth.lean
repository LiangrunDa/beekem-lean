module

public import Proofs.BeeKEM.Network
public import Proofs.BeeKEM.Security.Depth

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} {t l r : Tree U P} {N : Network U P} {s : View}
  {i n : Nat}

def addCountOn (N : Network U P) (s : View) : Nat :=
  (s.filter fun i ↦ (N.msg i).added.isSome).card

theorem addCountOn_mono {a b : View} (h : a ⊆ b) : addCountOn N a ≤ addCountOn N b :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem addCountOn_split (N : Network U P) (s : View) :
    addCountOn N s = addCountOn N (N.dag.prior s) + addCountOn N (N.dag.batch s) := by
  conv => lhs; rw [← N.dag.partition s]
  unfold addCountOn
  rw [Finset.filter_union]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro j hj hk
  exact N.dag.not_past _ (N.dag.before_batch (Finset.mem_filter.mp hj).1
    (Finset.mem_filter.mp hk).1)

def isAddition (m : Message U P) : Bool := m.added.isSome

theorem payload_count (N : Network U P) (s : View) :
    (N.payload s).countP isAddition = addCountOn N (N.dag.batch s) := by
  rw [Network.payload, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (Finset.sort_nodup _ _)),
    List.toFinset_filter, Finset.sort_toFinset]
  rfl

structure Fits (t : Tree U P) (n : Nat) : Prop where
  perfect : t.Perfect
  used : occupied t ≤ n + 1
  height : t.depth = Nat.clog 2 (occupied t + 1)

theorem Fits.mono (h : Fits t n) {m : Nat} (hm : n ≤ m) : Fits t m :=
  ⟨h.perfect, h.used.trans (Nat.succ_le_succ hm), h.height⟩

theorem Fits.create (u : U) (p : P.PK) : Fits (Tree.createGroup u p) n :=
  ⟨by simp [Tree.createGroup, Tree.Perfect, Tree.depth], Nat.succ_le_succ (Nat.zero_le _),
    (Nat.clog_eq_one (n := 2) (by decide) (by decide)).symm⟩

theorem Fits.add (h : Fits t n) (u : U) (p : P.PK) : Fits (t.addMember u p) (n + 1) := by
  refine ⟨Tree.perfect_add h.perfect _ _, ?_, ?_⟩
  · rw [occupied_add]
    exact Nat.succ_le_succ h.used
  · rw [occupied_add]
    exact depth_add h.perfect rfl h.height _ _

theorem occupied_mergeNode (l r : Tree U P) (old : List (Version P)) (ds : List P.PK)
    (v : Option (Version P)) :
    occupied (Tree.mergeNode l r old ds v) = occupied l + occupied r := by
  obtain ⟨_, h⟩ := Tree.mergeNode_shape l r old ds v
  rw [h, occupied]

theorem perfect_mergeNode (hl : l.Perfect) (hr : r.Perfect) (hd : l.depth = r.depth)
    (old : List (Version P)) (ds : List P.PK) (v : Option (Version P)) :
    (Tree.mergeNode l r old ds v).Perfect := by
  obtain ⟨_, h⟩ := Tree.mergeNode_shape l r old ds v
  rw [h]
  exact ⟨hl, hr, hd⟩

variable [DecidableEq U]

theorem occupied_splice (t : Tree U P) (u : U) (m : Patch P) (ds : List P.PK) :
    occupied (t.splice u m ds) = occupied t := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> rfl
  | node l r w il ir =>
    simp only [Tree.splice]
    split_ifs <;> simp [occupied_mergeNode, occupied, il, ir]
  | _ => rfl

theorem perfect_splice (h : t.Perfect) (u : U) (m : Patch P) (ds : List P.PK) :
    (t.splice u m ds).Perfect := by
  induction t with
  | leaf => rw [Tree.splice]; split <;> trivial
  | node l r w il ir =>
    simp only [Tree.splice]
    split_ifs
    · exact h
    · exact perfect_mergeNode h.1 (ir h.2.1) (by simpa using h.2.2) _ _ _
    · exact perfect_mergeNode (il h.1) h.2.1 (by simpa using h.2.2) _ _ _
  | _ => trivial

namespace Fits

theorem remove (h : Fits t n) (u : U) : Fits (t.removeMember u) n :=
  ⟨Tree.perfect_remove h.perfect u, by rw [occupied_remove]; exact h.used,
    by rw [Tree.depth_remove, occupied_remove, h.height]⟩

theorem install (h : Fits t n) (u : U) (m : Patch P) : Fits (t.install u m) n :=
  ⟨Tree.perfect_install h.perfect u m, by rw [occupied_install]; exact h.used,
    by rw [Tree.depth_install, occupied_install, h.height]⟩

theorem splice (h : Fits t n) (u : U) (m : Patch P) (ds : List P.PK) :
    Fits (t.splice u m ds) n :=
  ⟨perfect_splice h.perfect u m ds, by rw [occupied_splice]; exact h.used,
    by rw [Tree.depth_splice, occupied_splice, h.height]⟩

theorem apply (h : Fits t n) (m : Message U P) :
    Fits (m.apply t) (n + if isAddition m then 1 else 0) := by
  cases m with
  | add => exact h.add _ _
  | remove => exact h.remove _
  | update => exact h.install _ _

theorem one (h : Fits t n) (m : Message U P) :
    Fits (Batch.applyOne t m) (n + if isAddition m then 1 else 0) := by
  cases m with
  | add =>
    rw [Batch.applyOne]
    split
    · exact h.add _ _
    · exact h.mono (Nat.le_succ _)
  | remove => exact h.remove _
  | update => exact h.splice _ _ _

theorem pass (h : Fits t n) (ms : List (Message U P)) :
    Fits (Batch.pass t ms) (n + ms.countP isAddition) := by
  induction ms generalizing t n with
  | nil => exact h
  | cons m ms ih =>
    rw [List.countP_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (h.one m)

theorem reorder (h : Fits t n) (xs : List U) : Fits (Batch.reorder t xs) n := by
  induction xs generalizing t with
  | nil => exact h
  | cons u xs ih =>
    apply ih (t := Batch.reinsert t u)
    unfold Batch.reinsert
    split
    · exact h
    · exact h.splice _ _ _

theorem reblank (h : Fits t n) (xs : List U) : Fits (Batch.reblank t xs) n := by
  induction xs generalizing t with
  | nil => exact h
  | cons u xs ih => exact ih (h.remove u)

omit [DecidableEq U] in
theorem finish (h : Fits t n) : Fits (Batch.finish t) n := by
  match t with
  | .node _ _ [_] => exact ⟨h.perfect, h.used, h.height⟩
  | .leaf _ _ => exact create _ _
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact h

theorem merge (h : Fits t n) (ms : List (Message U P)) :
    Fits (Batch.merge t ms) (n + ms.countP isAddition) :=
  (((h.pass ms).reorder _).reblank _).finish

end Fits

omit [DecidableEq U] in
theorem addCountOn_singleton (N : Network U P) (i : Nat) :
    addCountOn N {i} = if isAddition (N.msg i) then 1 else 0 := by
  unfold addCountOn isAddition
  by_cases h : (N.msg i).added.isSome = true <;> simp [h, Finset.filter_singleton]

theorem materialize_fits (N : Network U P) (s : View) :
    Fits (N.materialize s) (addCountOn N s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have h := ih _ (N.dag.prior_lt hs)
      rw [addCountOn_split N s, Network.materialize, dite_eq_left hs]
      dsimp only
      split
      · rename_i he
        have e : N.dag.batch s = {s.max' hs} :=
          (congrArg N.dag.batch he).trans (N.dag.batch_event _)
        rw [e, addCountOn_singleton]
        exact h.apply _
      · rw [← payload_count]
        exact h.merge _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact Fits.create _ _

theorem depth_materialize (N : Network U P) (s : View) :
    (N.materialize s).depth ≤ Nat.clog 2 (addCountOn N s + 2) := by
  have h := materialize_fits N s
  rw [h.height]
  exact Nat.clog_mono_right _ (Nat.succ_le_succ h.used)

theorem challenge_layers_le (hc : N.dag.Closed s) (hi : i ∈ s) (hn : addCountOn N s ≤ n)
    (K : Keys P) (u : U) (τ : Tape P) :
    ((N.materialize (N.dag.past i)).plan K u τ).path.layers.length ≤ Nat.clog 2 (n + 2) := by
  rw [Tree.plan_length (materialize_fits N _).perfect]
  exact (depth_materialize N _).trans
    (Nat.clog_mono_right _ (Nat.add_le_add_right ((addCountOn_mono (hc i hi)).trans hn) _))

theorem honest_update_layers_le {K : Keys P} {ops : Nat → Action U P} {u : U}
    {patch : Patch P} {retired : List P.PK} (hc : N.dag.Closed s) (hh : N.Honest K ops s)
    (hi : i ∈ s) (hn : addCountOn N s ≤ n) (hm : N.msg i = .update u patch retired) :
    patch.layers.length ≤ Nat.clog 2 (n + 2) := by
  rw [(hh i hi).2] at hm
  cases he : ops i with
  | update x τ =>
    rw [he, Action.send] at hm
    cases hm
    exact challenge_layers_le hc hi hn K _ τ
  | _ => simp [he, Action.send] at hm

end Proofs.BeeKEM.Security
