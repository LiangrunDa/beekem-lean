module

public import Proofs.BeeKEM.Security.PhaseTrafficLongContact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

variable {m q k e : Nat} {x : User m} {s : View} {i : Wide.Slot q}
    {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {X : Mask m q} {use : Common.Access m}

variable {c d : Nat}

def FewRotations (k : Nat) (qs : List (Query (User m))) :=
  ∀ x s, Query.compromise x s ∈ qs → Timing.counter qs s x < k

theorem chain_cost (log : Actual g qs) (leak : Query.compromise x s ∈ qs) (seen : e ∈ s)
    {f : Fin k → Nat} (chain : UpdateChain g qs x f) (pos : 0 < k)
    (last : f ⟨k-1,by omega⟩ ∈ g.atEvent e) :
    k ≤ Timing.counter qs s x := by
  rw [Timing.counter_eq]
  have sub : Finset.univ.image f ⊆ rotations qs s x := by
    intro r hit
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
    exact mem_rotations.mpr ⟨g.event_subset (log.closed x s leak) seen
      (chain.before_end pos last i),chain.present i⟩
  simpa [Finset.card_image_of_injective _ chain.strictMono.injective] using
    Finset.card_le_card sub

theorem FewRotations.pcs (few : FewRotations k qs) (log : Actual g qs)
    (safe : BeePred g k qs) : BeePred g 0 qs := by
  intro a n d ask u v leak o latest
  rcases safe _ _ _ ask _ _ leak _ latest with ⟨pos,f,chain,_,last⟩ | pc | ⟨pos,f,chain,last,_⟩
  · exact ((few _ _ leak).not_ge (chain_cost log leak (ctou_seen latest).1 chain pos last)).elim
  · exact Or.inr (Or.inl pc)
  exact ((few _ _ leak).not_ge (chain_cost log leak (ctou_seen latest).1 chain pos last)).elim

def Earlier (g : DAG) (qs : List (Query (User m))) :=
  ∀ c, Asked qs c → ∀ x s, Query.compromise x s ∈ qs →
    ∀ e ∈ s, IsUpdate qs e → e ∈ g.past c

theorem earlier_iff (safe : BeePred g k qs) : Earlier g qs ↔ BeePred g 0 qs := by
  constructor
  · intro all a n d ask u v leak o latest
    have old := ctou_seen latest
    exact Or.inr (Or.inl ((safe.classify ask leak latest).2.1.mp
      (all d ⟨a,n,ask⟩ u v leak o old.1 old.2)))
  intro large d ask u v leak j mem up
  obtain ⟨a,n,challenge⟩ := ask
  obtain ⟨o,latest,prev⟩ := ctou_covers (g := g) mem up
  rcases large _ _ _ challenge _ _ leak _ latest with ⟨none,_⟩ | pc | ⟨none,_⟩
  · exact (Nat.lt_irrefl _ none).elim
  · exact before_of_at_before prev pc.before
  exact (Nat.lt_irrefl _ none).elim

def Local (g : DAG) (qs : List (Query (User m))) :=
  ∀ x s, Query.compromise x s ∈ qs → ∀ c, Checkpoint qs c →
    ∀ d ∈ g.atEvent c, ∀ a, Query.update a d ∈ qs → x ≠ a →
      Roster.active g qs d x = true → Contact g qs d x s

theorem Local.contacts (h : Local t.dag t.log) (q : Nat) : Contacts q t := by
  rintro i point j path u v leak ⟨active,a,up,ne⟩
  exact h u v leak _ point _ path.in_view a up ne active

theorem Local.clear (h : Local t.dag t.log) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log)
    (old : Earlier t.dag t.log ∨ FewRotations k t.log ∨ t.log.length < k) :
    Clear q t := by
  apply (h.contacts q).clear log
  rcases old with order | few | long
  · exact (earlier_iff safe).mp order
  · exact few.pcs log.toActual safe
  exact Phase.large long safe 0

def Posted (g : DAG) (qs : List (Query (User m))) :=
  ∀ x s, Query.compromise x s ∈ qs →
    JoinedFirst qs x ∧ (∃ e ∈ s, IsUpdate qs e) ∧
    ∀ d, 0 < d → ∀ a, Query.update a d ∈ qs → x ≠ a → Roster.active g qs d x = true →
      (∃ r ∈ g.past d, Query.update x r ∈ qs ∧ r ∉ s) ∨ Anchored g qs d

theorem Posted.local (h : Posted g qs) (log : Actual g qs) : Local g qs := by
  intro u v leak j point r mem a up ne active
  obtain ⟨first,positive,step⟩ := h _ _ leak
  have pos := (log.event point.2.1 point.2.2).pos r mem
  have earlier := first.in_order (log.past r pos ⟨a,up⟩)
  rcases step r pos a up ne active with ⟨l,prior,rot,new⟩ | anchor
  · exact Or.inl ⟨⟨l,prior,log.past r pos ⟨a,up⟩ _ prior,rot,earlier _ prior rot⟩,
      l,prior,rot,new⟩
  exact Or.inr ⟨anchor,Or.inr ⟨positive,earlier⟩⟩

theorem Keeps.few (h : Keeps k qs) (log : Actual g qs) : FewRotations k qs := by
  intro u v leak
  refine lt_of_le_of_lt (b := Scan.issuedAfter qs v u 0) ?_ (h u v leak 0)
  rw [Timing.counter_eq]
  apply Finset.card_le_card
  intro d mem
  obtain ⟨seen,up⟩ := mem_rotations.mp mem
  exact Finset.mem_filter.mpr
    ⟨Scan.mem_personalEvents.mpr ⟨seen,.inr up⟩,log.positive u v leak d seen⟩

def Refreshed (g : DAG) (qs : List (Query (User m))) :=
  ∀ x s, Query.compromise x s ∈ qs → ∀ c, Checkpoint qs c →
    ∀ d ∈ g.atEvent c, ∀ a, Query.update a d ∈ qs → x ≠ a →
      Roster.active g qs d x = true →
        ∃ l ∈ g.past d, Query.update x l ∈ qs ∧ l ∉ s ∧
          ∀ u ∈ g.past d, ∀ b, Query.add b x u ∈ qs → u < l

theorem Refreshed.local (h : Refreshed g qs) (log : Actual g qs) : Local g qs := by
  intro u v leak j point d mem a up ne active
  obtain ⟨l,prior,rot,new,early⟩ := h u v leak j point d mem a up ne active
  have pos := (log.event point.2.1 point.2.2).pos d mem
  exact Or.inl ⟨⟨l,prior,log.past d pos ⟨a,up⟩ _ prior,rot,early⟩,l,prior,rot,new⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
