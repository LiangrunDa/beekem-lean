module

public import Proofs.BeeKEM.Security.LiveAgreementStable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement.StableLog

open List

variable {U : Type} {g d : DAG} {ys qs : List (Query U)} {s : View}
    {u x : U} {k n c i o : Nat} (h : StableLog g d ys qs)

include h

theorem head (old : s ⊆ generated ys) : Head g s i ↔ Head d s i := by
  unfold Head
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun seen ↦ by
    rw [h.same _ (old seen)]

theorem occurs (old : i ∈ generated ys) : IsUpdate ys i ↔ IsUpdate qs i :=
  ⟨fun ⟨a,y⟩ ↦ ⟨a,h.prefix.subset y⟩,h.isUpdate old⟩

theorem event (old : i ∈ generated ys) : g.atEvent i = d.atEvent i := by
  rw [DAG.atEvent,DAG.atEvent,h.same _ old]

theorem latest (old : s ⊆ generated ys) (seen : i ∈ s) :
    LatestAt g ys s i o ↔ LatestAt d qs s i o := by
  unfold LatestAt
  rw [h.event (old seen)]
  refine and_congr_right fun ho ↦ ?_
  rw [h.occurs (old ho)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  rw [h.occurs (old hj),h.same _ (old hj)]

theorem latest_set (leak : Query.compromise x s ∈ ys) :
    ctou g ys s = ctou d qs s := by
  have old := h.leak _ _ leak
  ext o
  refine exists_congr fun i ↦ ?_
  rw [h.head old]
  exact and_congr_right fun top ↦ h.latest old top.1

theorem chain (f : Fin k → Nat) (old : ∀ i, f i ∈ generated ys) :
    UpdateChain g ys x f ↔ UpdateChain d qs x f := by
  constructor
  · intro a
    refine ⟨fun i ↦ h.prefix.subset (a.present i),?_⟩
    intro i j lt
    rw [← h.same _ (old j)]
    exact a.ordered lt
  · intro a
    refine ⟨fun i ↦ h.update (old i) (a.present i),?_⟩
    intro i j lt
    rw [h.same _ (old j)]
    exact a.ordered lt

theorem old_chain {f : Fin k → Nat} (pos : 0 < k)
    (atEnd : f ⟨k-1,by omega⟩ ∈ generated ys) (a : UpdateChain g ys x f ∨ UpdateChain d qs x f)
    (i : Fin k) : f i ∈ generated ys := by
  let last : Fin k := ⟨k-1,by omega⟩
  rcases lt_or_eq_of_le (show i ≤ last by change i.val ≤ k - 1; omega) with lt | eq
  · refine h.closed (f last) atEnd ?_
    rcases a with a | a
    · rw [← h.same _ atEnd]
      exact a.ordered lt
    · exact a.ordered lt
  · rw [eq]
    exact atEnd

theorem proper {f : Fin k → Nat} (pos : 0 < k) (old : o ∈ generated ys)
    (final : f ⟨k-1,by omega⟩ ∈ d.atEvent o) :
    (UpdateChain g ys x f ∧ c ∈ g.past (f ⟨0,pos⟩)) ↔
    (UpdateChain d qs x f ∧ c ∈ d.past (f ⟨0,pos⟩)) := by
  have m := h.at_event old final
  constructor
  · rintro ⟨a,l⟩
    have pre := h.old_chain pos m (.inl a)
    rw [h.same _ (pre _)] at l
    exact ⟨(h.chain f pre).mp a,l⟩
  · rintro ⟨a,l⟩
    have pre := h.old_chain pos m (.inr a)
    rw [← h.same _ (pre _)] at l
    exact ⟨(h.chain f pre).mpr a,l⟩

theorem fsu (old : o ∈ generated ys) : FSU g k ys c x o ↔ FSU d k qs c x o := by
  refine exists_congr fun pos ↦ exists_congr fun f ↦ ?_
  rw [h.event old, ← and_assoc, ← and_assoc]
  exact and_congr_left fun final ↦ h.proper pos old final

theorem pcs (asked : Query.challenge u n c ∈ ys) : PCS g ys c x o ↔ PCS d qs c x o := by
  refine exists_congr fun i ↦ ?_
  rw [DAG.atEvent,DAG.atEvent,h.challenge_same asked, ← and_assoc, ← and_assoc]
  refine and_congr_left fun atC ↦ ?_
  have pre (lt : o < i) : i ∈ generated ys := by
    rcases Finset.mem_insert.mp atC with rfl | past
    · exact h.challenge _ _ _ asked ((Nat.zero_le _).trans_lt lt)
    · exact h.challenge_old asked past
  constructor
  · rintro ⟨a,l⟩
    rw [h.same _ (pre (g.ranked l))] at l
    exact ⟨h.prefix.subset a,l⟩
  · rintro ⟨a,l⟩
    have old := pre (d.ranked l)
    rw [← h.same _ old] at l
    exact ⟨h.update old a,l⟩

theorem concurrent (asked : Query.challenge u n c ∈ ys) (old : i ∈ generated ys) :
    Concurrent g c i ↔ Concurrent d c i := by
  rw [Concurrent, Concurrent,h.challenge_same asked,h.same _ old]

theorem cfs (asked : Query.challenge u n c ∈ ys) (old : o ∈ generated ys) :
    CFS g k ys c x o ↔ CFS d k qs c x o := by
  refine exists_congr fun pos ↦ exists_congr fun f ↦ ?_
  rw [h.event old,h.concurrent asked old]
  constructor
  · rintro ⟨a,fin,j,l⟩
    have pre := h.old_chain pos (h.at_event old fin) (.inl a)
    exact ⟨(h.chain f pre).mp a,fin,(h.concurrent asked (pre _)).mp j,l⟩
  · rintro ⟨a,fin,j,l⟩
    have pre := h.old_chain pos (h.at_event old fin) (.inr a)
    exact ⟨(h.chain f pre).mpr a,fin,(h.concurrent asked (pre _)).mpr j,l⟩

theorem safe (ok : BeePred d k qs) : BeePred g k ys := by
  intro a count u asked y v leak op latest
  have old := h.leak _ _ leak (ctou_seen latest).1
  rw [h.fsu old, h.pcs asked, h.cfs asked old]
  rw [h.latest_set leak] at latest
  exact ok _ _ _ (h.prefix.subset asked) _ _ (h.prefix.subset leak) op latest

end Proofs.BeeKEM.Security.Live.Agreement.StableLog
