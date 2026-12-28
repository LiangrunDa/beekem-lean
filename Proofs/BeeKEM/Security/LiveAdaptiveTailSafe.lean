module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

def Ready (k : Nat) (us : List U) (r : U → Nat) (leak : U → Bool) : Prop :=
  ∀ x ∈ us, leak x = true → 0 < k ∧ k ≤ r x

namespace Completed

variable [DecidableEq U] {I : Public.Inputs U P} {a b x : U} {xs : List U} {p i c k : Nat}
    {watch : Watch} {g d : Public.Group U P} {ys : List (Query U)}
    {r : U → Nat} {leak : U → Bool} {tr : Transcript U}
    (h : Completed I a b xs p watch g d ys r leak tr)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length
local notation "z" => rolled I r d (us)

include h

theorem safe (enough : Ready k (us) r leak) : BeePred tr.dag k tr.log := by
  intro y ctr num ask who s exp o ho
  have hit : (y,num) ∈ (us).zipIdx e := h.valid.classify _ ask
  rcases h.exposed exp with ⟨rfl, j, _, bound, _, rfl⟩ | ⟨inside, take, rfl⟩
  · right; left
    refine ⟨p+3, h.valid.recovery, ?_, Finset.mem_insert_of_mem ?_⟩
    · rw [h.repair_past]
      have seen := Finset.mem_Ico.mp (ctou_seen ho).1
      exact Finset.mem_Ico.mpr (by omega)
    · exact h.valid.past _ _ hit
  · obtain ⟨lo, done, sent⟩ := h.rotated inside
    obtain ⟨pos, le⟩ := enough who inside take
    left
    rw [h.dag] at ho ⊢
    exact done.window.forward sent pos le (h.timeline.joined.sent _ _ hit).1 ho

theorem necessary (ok : BeePred tr.dag k tr.log) (ask : Query.challenge x c i ∈ tr.log) :
    Ready k (us) r leak := by
  intro u member take
  have hit : (x,i) ∈ (us).zipIdx e := h.valid.classify _ ask
  have got := h.seen member x i hit
  obtain ⟨o, ho, above⟩ := ctou_covers (g := tr.dag) got ⟨_, h.posted hit⟩
  have classified := ok.classify ask (h.late member take) ho
  obtain ⟨pos, f, chain, first, last⟩ := classified.1.mp
    ((Finset.mem_insert.mp above).resolve_left classified.2.2.2)
  obtain ⟨lo, done, _⟩ := h.rotated member
  have closed : tr.dag.Closed ((z).inbox u) := by
    rw [h.dag]
    exact (z).localClosed u
  have sub : Finset.univ.image f ⊆ Finset.Ico lo (lo+r u) := by
    intro j mem
    obtain ⟨rank, _, rfl⟩ := Finset.mem_image.mp mem
    have isLater : i ∈ tr.dag.past (f rank) := by
      have firstRank : (⟨0, pos⟩ : Fin k) ≤ rank := Nat.zero_le _
      rcases firstRank.eq_or_lt with eq | lt
      · rw [← eq]; exact first
      · exact tr.dag.trans (chain.ordered lt) first
    have inside := tr.dag.event_subset closed (ctou_seen ho).1 (chain.before_end pos last rank)
    rw [done.window.view] at inside
    refine (Finset.mem_union.mp inside).resolve_left fun past ↦ ?_
    have old : f rank < d.rank := lt_nextId past
    rw [h.timeline.joined.rank] at old
    have low := (List.mem_zipIdx hit).1
    have later := tr.dag.ranked isLater
    rcases h.valid.classify _ (chain.present rank) with ⟨_, early⟩ | wave | zero | high
    · unfold target at low; omega
    · rw [h.prior wave] at isLater
      exact (h.timeline.joined.sent _ _ hit).2.1 isLater
    · omega
    · exact old.not_ge high
  exact ⟨pos, by simpa [Finset.card_image_of_injective _ chain.strictMono.injective] using
    Finset.card_le_card sub⟩

theorem predicate (k : Nat) :
    BeePred tr.dag k tr.log ↔ challengeCount tr.log = 0 ∨ Ready k (us) r leak := by
  constructor
  · intro ok
    by_cases any : ∃ u ctr num, Query.challenge u ctr num ∈ tr.log
    · obtain ⟨u, ctr, num, hit⟩ := any
      exact .inr (h.necessary ok hit)
    · left
      apply List.countP_eq_zero.mpr
      intro q mem
      cases q with
      | challenge u ctr num => exact (any ⟨u, ctr, num, mem⟩).elim
      | _ => exact Bool.false_ne_true
  · rintro (none | enough)
    · intro u ctr num hit
      exact (List.countP_eq_zero.mp none _ hit rfl).elim
    · exact h.safe enough

theorem scored (ask : Query.challenge x c i ∈ tr.log) (yes : tr.guess = true) :
    Screen.Accept k (i - 1) tr ↔ Ready k (us) r leak := by
  have hit : (x,i) ∈ (us).zipIdx e := h.valid.classify _ ask
  have low := (List.mem_zipIdx hit).1
  have index : i-1+1 = i := by unfold target at low; omega
  refine ⟨fun score ↦ h.necessary score.1.1 ask, fun enough ↦
    ⟨⟨h.safe enough, yes⟩, ⟨x, c, ?_⟩, x, ?_⟩⟩
  · rw [index]; exact ask
  · rw [index]; exact h.posted hit

end Completed

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
