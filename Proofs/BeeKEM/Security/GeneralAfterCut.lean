module

public import Proofs.BeeKEM.Security.GeneralArchiveAdvance

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

variable {U : Type} {P : Suite} {N : Network U P} {s all : View} {qs : List (Query U)}
  {i c k ctr idx r : Nat} {a x : U}

def AfterCut (N : Network U P) (s : View) (x : U) (k r : Nat) : Prop :=
  0 < k → ∃ (pos : 0 < k) (f : Fin k → Nat), StrictMono f ∧
    (∀ j, f j ∈ s ∧ (N.msg (f j)).Rotates x) ∧ r < f ⟨0, pos⟩

def EarlierAdds (N : Network U P) (s : View) (x : U) (r : Nat) : Prop :=
  ∀ i ∈ s, (N.msg i).Adds x → ∀ j ∈ s, r < j → (N.msg j).Rotates x → i < j

theorem EarlierAdds.of_enrolled (enrolled : EnrolledFirst N all x) (sub : s ⊆ all) :
    EarlierAdds N s x r := fun i hi add j hj _ rot ↦ enrolled i j (sub hi) (sub hj) add rot

theorem EarlierAdds.of_prefix (early : ∀ i ∈ s, (N.msg i).Adds x → i ≤ r) :
    EarlierAdds N s x r := fun i hi add _ _ late _ ↦ (early i hi add).trans_lt late

namespace AfterCut

theorem of_count (hist : RecordsRotations N qs s)
    (large : k ≤ ((Security.rotations qs s x).filter (r < ·)).card) :
    AfterCut N s x k r := by
  intro pos
  let kept := (Security.rotations qs s x).filter (r < ·)
  let f (i : Fin k) := kept.orderEmbOfFin rfl (Fin.castLE large i)
  have mem (i : Fin k) : f i ∈ kept := kept.orderEmbOfFin_mem rfl _
  refine ⟨pos, f, fun _ _ lt ↦ (kept.orderEmbOfFin rfl).strictMono lt, ?_,
    (Finset.mem_filter.mp (mem ⟨0, pos⟩)).2⟩
  intro i
  obtain ⟨hi, up⟩ := mem_rotations.mp (Finset.mem_filter.mp (mem i)).1
  exact ⟨hi, (hist _ hi x).mp up⟩

theorem of_chain {o : Nat} (closed : N.dag.Closed s) (hist : RecordsRotations N qs s)
    (ho : o ∈ s) {f : Fin k → Nat} (steps : UpdateChain N.dag qs x f) (pos : 0 < k)
    (last : f ⟨k-1, by omega⟩ ∈ N.dag.atEvent o) (first : r < f ⟨0, pos⟩) :
    AfterCut N s x k r := by
  intro _
  refine ⟨pos, f, steps.strictMono, ?_, first⟩
  intro i
  have hi := N.dag.event_subset closed ho (steps.before_end pos last i)
  exact ⟨hi, (hist _ hi x).mp (steps.present i)⟩

theorem received (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (hx : Query.compromise x s ∈ qs) (closed : N.dag.Closed s)
    (hist : RecordsRotations N qs s) (seen : c ∈ s) (up : IsUpdate qs c) (le : r ≤ c) :
    AfterCut N s x k r := by
  obtain ⟨o, ho, sub⟩ := ctou_covers (g := N.dag) seen up
  have classified := safe.classify hc hx ho
  have lt := (Finset.mem_insert.mp sub).resolve_left classified.2.2.2
  obtain ⟨pos, f, steps, first, last⟩ := classified.1.mp lt
  exact of_chain closed hist (ctou_seen ho).1 steps pos last (le.trans_lt (N.dag.ranked first))

theorem advanced (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (hx : Query.compromise x s ∈ qs) (closed : N.dag.Closed s)
    (hist : RecordsRotations N qs s) (seen : Advanced N.dag qs k c s)
    (early : ∀ i ∈ s, i ≤ r → (N.msg i).Rotates x → i ∈ N.dag.atEvent c) :
    AfterCut N s x k r := by
  intro pos
  obtain ⟨o, ho, never⟩ := seen.successor pos
  have enough (f : Fin k → Nat) (steps : UpdateChain N.dag qs x f)
      (last : f ⟨k-1, by omega⟩ ∈ N.dag.atEvent o)
      (first : f ⟨0, pos⟩ ∉ N.dag.atEvent c) : AfterCut N s x k r := by
    have h0 := N.dag.event_subset closed (ctou_seen ho).1 (steps.before_end pos last ⟨0, pos⟩)
    exact of_chain closed hist (ctou_seen ho).1 steps pos last (lt_of_not_ge fun le ↦
      first (early _ h0 le ((hist _ h0 x).mp (steps.present _))))
  rcases safe a ctr c hc x s hx o ho with fsu | pcs | cfs
  · obtain ⟨_, f, steps, first, last⟩ := fsu
    exact enough f steps last (fun he ↦ N.dag.not_past c (before_of_before_at first he)) pos
  · exact (never pcs.before).elim
  · obtain ⟨_, f, steps, last, first, _⟩ := cfs
    exact enough f steps last (fun he ↦
      (Finset.mem_insert.mp he).elim (Ne.symm first.1) first.2.2) pos

variable [DecidableEq U]

theorem kept (h : AfterCut N s x k r) (early : EarlierAdds N s x r)
    (mem : idx ∈ (Retention.last k).keep (N.issued s x)) :
    ∃ i ∈ s, r < i ∧ (N.msg i).Rotates x ∧ idx = i+1 := by
  have issued := issued_of_kept mem
  have small := (mem_newest issued).mp mem
  have pos := (Nat.zero_le _).trans_lt small
  obtain ⟨_, f, strict, events, first⟩ := h pos
  by_contra notLate
  have sub : Finset.univ.image (Nat.succ ∘ f) ⊆ (N.issued s x).filter (idx < ·) := by
    intro b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hj, rot⟩ := events j
    have late := first.trans_le (strict.monotone (show (⟨0, pos⟩ : Fin k) ≤ j from Nat.zero_le _))
    refine Finset.mem_filter.mpr ⟨issued_succ_iff.mpr ⟨hj, .inr rot⟩, ?_⟩
    cases idx with
    | zero => exact Nat.succ_pos _
    | succ i =>
      obtain ⟨hi, add | update⟩ := issued_succ_iff.mp issued
      · exact Nat.succ_lt_succ (early _ hi add _ hj late rot)
      · have old : i ≤ r := le_of_not_gt (fun ht ↦ notLate ⟨i, hi, ht, update, rfl⟩)
        exact Nat.succ_lt_succ (old.trans_lt late)
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (Nat.succ_injective.comp strict.injective),
    Finset.card_univ, Fintype.card_fin] at le
  exact small.not_ge le

theorem retained (h : AfterCut N s x k r) (early : EarlierAdds N s x r)
    {address : Option Nat} (held : Retained N s x k address) :
    ∃ i ∈ s, r < i ∧ (N.msg i).Rotates x ∧ address = some i := by
  rcases held with ⟨_, empty, pos⟩ | ⟨idx, mem, rfl⟩
  · obtain ⟨_, f, _, events, _⟩ := h pos
    obtain ⟨hi, rot⟩ := events ⟨0, pos⟩
    have issued : f ⟨0, pos⟩ + 1 ∈ N.issued s x := issued_succ_iff.mpr ⟨hi, .inr rot⟩
    rw [empty] at issued
    contradiction
  · obtain ⟨i, hi, lt, rot, rfl⟩ := h.kept early mem
    refine ⟨i, hi, lt, rot, ?_⟩
    cases eq : N.msg i <;> simp [eq, Message.Rotates, entry, Network.isUpdate] at rot ⊢

end AfterCut
end Proofs.BeeKEM.Security.Live.Archive
