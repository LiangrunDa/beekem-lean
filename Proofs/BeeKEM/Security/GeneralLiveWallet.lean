module

public import Proofs.BeeKEM.Security.GeneralOperationLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  {y z : Sample U P} {s : View}

theorem Extends.unchanged (ext : Extends y z) (ne : y.seen.Nonempty) :
    Unchanged y.net z.net y.seen := by
  let i := y.seen.min' ne
  have hi : i ∈ y.seen := y.seen.min'_mem ne
  have past : y.net.dag.past i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    exact (y.net.dag.ranked hj).not_ge (y.seen.min'_le j (y.closed i hi hj))
  have tree := ext.tree i hi
  rw [ext.past i hi, past, Network.start, Network.start, Tree.createGroup, Tree.createGroup] at tree
  obtain ⟨creator, initial⟩ := Tree.leaf.inj (Tree.node.inj tree).1
  exact ⟨creator, initial, ext.past, fun _ hi ↦ (ext.retained _ hi).2⟩

namespace Archive

variable (D : Data U Ω P n)

def heldAt (seed : Ω) (y : Sample U P) (s : View) (x : U) (k : Nat) :
    List (P.PK × P.SK) :=
  if y.net.issued s x = ∅ then D.pending seed k x else y.net.wallet y.keys s x (.last k)

structure Captured (seed : Ω) (y : Sample U P) (k : Nat) (x : U)
    (z : Snapshot U P) : Prop where
  subset : z.seen ⊆ y.seen
  closed : y.net.dag.Closed z.seen
  held : z.held = heldAt D seed y z.seen x k

variable {D} {st after : State U Ω P}

theorem heldAt_empty (src : D.Sourced st) (x : U) (k : Nat) :
    heldAt D st.seed (D.sample st) ∅ x k = D.pending st.seed k x := by
  by_cases creator : x = (D.sample st).net.creator
  · subst x
    have hs : (D.sample st).net.issued ∅ (D.sample st).net.creator = {0} := by
      ext j
      cases j <;> simp [Network.issued, Network.personal]
    cases k <;> simp [heldAt, hs, Network.wallet, Network.archive, Retention.keep,
      Network.personal, Data.pending, src.initial, src.keys]
  · simp [heldAt, Network.issued, Network.personal, creator]

theorem original (src : D.Sourced st) (x : U) (k : Nat) :
    (D.snapshot st k x).held = heldAt D st.seed (D.sample st) (st.inbox x) x k := by
  rcases st with ⟨seed, _ | g⟩
  · exact (heldAt_empty src x k).symm
  · rfl

theorem inbox (D : Data U Ω P n) (st : State U Ω P) (x : U) :
    st.inbox x ⊆ (D.sample st).seen ∧ (D.sample st).net.dag.Closed (st.inbox x) := by
  rcases st with ⟨_, _ | g⟩
  · exact ⟨Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  · exact ⟨g.sub x, g.closed x⟩

theorem captured (src : D.Sourced st) (post : D.Progress st after) (x : U) (k : Nat) :
    Captured D st.seed (D.sample after) k x (D.snapshot st k x) := by
  obtain ⟨sub, closed⟩ := inbox D st x
  have ext := post.extendsSample
  refine ⟨fun _ hi ↦ (ext.retained _ (sub hi)).1, ?_, ?_⟩
  · intro i hi
    rw [ext.past i (sub hi)]
    exact closed _ hi
  · rw [original src]
    change heldAt D st.seed (D.sample st) (st.inbox x) x k =
      heldAt D st.seed (D.sample after) (st.inbox x) x k
    by_cases live : (st.inbox x).Nonempty
    · obtain ⟨i, hi⟩ := live
      have stable := (ext.unchanged ⟨i, sub hi⟩).restrict sub
      rw [heldAt, heldAt, stable.issued, ext.keys i (sub hi), stable.wallet]
    · rw [Finset.not_nonempty_iff_eq_empty.mp live, heldAt_empty src, ← post.seed,
        heldAt_empty (post.sourced src)]

end Archive
end Proofs.BeeKEM.Security.Live
