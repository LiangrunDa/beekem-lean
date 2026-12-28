module

public import Proofs.BeeKEM.Security.LiveWaveRoundSafe
public import Proofs.BeeKEM.Security.GeneralOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave.Room

variable {U : Type} {P : Suite} [DecidableEq U] (t : Tree U P)

theorem apply_le (m : Message U P) : occupied t ≤ occupied (m.apply t) := by
  cases m with
  | add => rw [Message.apply, occupied_add]; exact Nat.le_succ _
  | _ => exact (apply_occupied _ rfl).ge

theorem one_le (m : Message U P) : occupied t ≤ occupied (Batch.applyOne t m) := by
  cases m with
  | add =>
    rw [Batch.applyOne]
    split
    · rw [occupied_add]; exact Nat.le_succ _
    · exact le_rfl
  | _ => exact (one_occupied _ rfl).ge

theorem pass_le (ms : List (Message U P)) : occupied t ≤ occupied (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact le_rfl
  | cons m ms ih => exact (one_le t m).trans (ih (Batch.applyOne t m))

theorem merge_le (ms : List (Message U P)) : occupied t ≤ occupied (Batch.merge t ms) := by
  simp only [Batch.merge, finish_occupied, reblank_occupied, reorder_occupied]
  exact pass_le t ms

theorem lower {N : Network U P} {v s : View} (h : Barrier N.dag v s) :
    occupied (N.materialize v) ≤ occupied (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : s = v
    · rw [eq]
    have pos : s.Nonempty := by
      obtain ⟨i, hi⟩ := Finset.sdiff_nonempty.mpr fun le ↦ eq (Finset.Subset.antisymm le h.sub)
      exact ⟨i, (Finset.mem_sdiff.mp hi).1⟩
    have lt := N.dag.prior_lt pos
    have prev := ih _ lt (h.restrict (h.le_prior eq) lt.1)
    conv_rhs => rw [Network.materialize, dite_eq_left pos]
    dsimp only
    split
    · exact prev.trans (apply_le _ _)
    · exact prev.trans (merge_le _ _)

theorem count_issue (g : Public.Group U P) (u : U) (msg : Message U P) :
    let b := g.publish u msg
    addCountOn b.net b.seen = addCountOn g.net g.seen + if msg.added.isSome then 1 else 0 := by
  let N := g.network u msg
  have stable := g.unchanged u msg
  have current : N.msg g.rank = msg := ite_eq_left rfl
  have old : g.seen.filter (fun i ↦ (N.msg i).added.isSome) =
      g.seen.filter (fun i ↦ (g.net.msg i).added.isSome) :=
    Finset.filter_congr fun i hi ↦ by rw [stable.msg _ hi]
  have fresh : g.rank ∉ g.seen.filter (fun i ↦ (g.net.msg i).added.isSome) :=
    fun h ↦ nextId_fresh _ (Finset.mem_filter.mp h).1
  change addCountOn N (insert g.rank g.seen) = _
  rw [addCountOn, addCountOn, Finset.filter_insert, current, old]
  split
  · rw [Finset.card_insert_of_notMem fresh]
  · rfl

structure Ready (v : View) (m r : Nat) (g : Public.Group U P) : Prop where
  prefixSize : occupied (g.net.materialize v) = m+1
  shared : ∀ u, v ⊆ g.inbox u
  prior : Barrier g.net.dag v g.seen
  room : addCountOn g.net g.seen + 2 + r ≤ 2 ^ Nat.clog 2 (m+2)

variable {v : View} {m r : Nat} {g : Public.Group U P}

namespace Ready

variable (h : Ready v m r g)
include h

theorem depth (u : U) : (g.tree u).depth = Nat.clog 2 (m+2) := by
  rw [Public.Group.tree]
  apply le_antisymm
  · apply (depth_materialize _ _).trans
    apply Nat.clog_le_of_le_pow
    exact (Nat.add_le_add_right (addCountOn_mono (N := g.net) (g.sub u)) 2).trans
      ((Nat.le_add_right _ _).trans h.room)
  · rw [(materialize_fits _ _).height]
    have early := lower (N := g.net) (h.prior.restrict (h.shared u) (g.sub u))
    rw [h.prefixSize] at early
    exact Nat.clog_mono_right 2 (Nat.succ_le_succ early)

theorem mono {s : Nat} (le : s ≤ r) : Ready v m s g :=
  ⟨h.prefixSize, h.shared, h.prior, (Nat.add_le_add_left le _).trans h.room⟩

theorem receive (u : U) (i : Nat) (hi : i ∈ g.seen) : Ready v m r (g.receive u i hi) := by
  refine ⟨h.prefixSize, fun a ↦ ?_, h.prior, h.room⟩
  change v ⊆ g.merge u i a
  unfold Public.Group.merge
  split
  · exact (h.shared a).trans Finset.subset_union_left
  · exact h.shared a

theorem publish (u : U) (msg : Message U P) {s : Nat}
    (le : (if msg.added.isSome then 1 else 0) + s ≤ r) : Ready v m s (g.publish u msg) := by
  have stable := g.unchanged u msg
  refine ⟨(congrArg occupied (stable.restrict h.prior.sub).materialize).trans h.prefixSize,
    ?_, ⟨h.prior.sub.trans (Finset.subset_insert _ _), ?_⟩, ?_⟩
  · intro a
    change v ⊆ g.advance u a
    unfold Public.Group.advance
    split
    · exact (h.shared a).trans (Finset.subset_insert _ _)
    · exact h.shared a
  · intro e he out
    change v ⊆ (g.network u msg).dag.past e
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (show (g.network u msg).dag.past g.rank = g.inbox u from
        parents_new _ _ _).symm ▸ h.shared u
    · rw [stable.past _ he]
      exact h.prior.prior e he out
  · rw [count_issue]
    have room := h.room
    omega

end Ready
end Proofs.BeeKEM.Security.Live.Wave.Room
