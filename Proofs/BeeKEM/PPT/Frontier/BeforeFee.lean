module

public import Proofs.BeeKEM.PPT.Frontier.BeforeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before

open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Finset

variable {M Q h k : Nat} {hh : 0 < h} {t : Transcript (User M)}

private theorem visit_iff {qs : List (Query (User M))} {c : Neighborhood.Coord M Q} :
    c ∈ visit Q qs ↔ ∃ x s, Query.compromise x s ∈ qs ∧ Sum.inl x = c := by
  rw [visit,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨e,he,eq⟩
    cases e <;> try contradiction
    exact ⟨_,_,he,Option.some.inj eq⟩
  rintro ⟨x,s,he,rfl⟩
  exact ⟨_,he,rfl⟩

private theorem leak_count {U : Type} (qs : List (Query U)) :
    (Scan.leaks qs).length = qs.countP read := by
  induction qs with
  | nil => rfl
  | cons e qs ih =>
    unfold Scan.leaks at ih ⊢
    cases e <;> simp [read,List.countP_cons,ih]

private theorem early_wallet {x : User M} {s : View} {c : Neighborhood.Coord M Q}
    (pos : 0 < k) (no : ¬ ∃ o ∈ s, IsUpdate t.log o) :
    c ∈ Exposure.wallet Q k t x s ↔ Sum.inl x = c := by
  cases c with
  | inl u =>
    rw [Exposure.initial_mem,TracePlan.no_later no,and_iff_left pos,Sum.inl.injEq]
  | inr j =>
    rw [Exposure.row_mem]
    exact ⟨fun h ↦ (no ⟨_,h.1,x,h.2.1⟩).elim,fun eq ↦ nomatch eq⟩

theorem split_fee (run : Replay.RealLog Q hh k t) (pos : 0 < k)
    (none : ∀ {x : User M} {s : View}, Query.compromise x s ∈ early t →
      ¬ ∃ o ∈ s, IsUpdate t.log o) :
    ∃ E : Finset (Neighborhood.Coord M Q), E.card ≤ k * later t ∧
      visit Q (early t) ∪ E = Exposure.revealed Q k t := by
  let reads := (Scan.leaks (late t)).toFinset
  let E := reads.biUnion fun v ↦ Exposure.wallet Q k t v.1 v.2
  refine ⟨E,?_,?_⟩
  · calc
      E.card ≤ reads.card * k := card_biUnion_le_card_mul _ _ _ fun _ _ ↦
        Exposure.wallet_bound run _ _
      _ ≤ k * later t := by
        rw [Nat.mul_comm,later,← leak_count]
        exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)
  have split (e : Query (User M)) : e ∈ t.log ↔ e ∈ early t ∨ e ∈ late t := by
    rw [← List.mem_append,early,late,List.takeWhile_append_dropWhile]
  ext c
  simp only [mem_union,visit_iff,E,reads,mem_biUnion,Prod.exists,List.mem_toFinset,
    Scan.mem_leaks,Exposure.mem_revealed]
  constructor
  · rintro (⟨x,s,req,eq⟩ | ⟨x,s,req,mem⟩)
    · exact ⟨x,s,(split _).mpr (.inl req),(early_wallet pos (none req)).mpr eq⟩
    exact ⟨x,s,(split _).mpr (.inr req),mem⟩
  rintro ⟨x,s,req,mem⟩
  rcases (split _).mp req with first | last
  · exact .inl ⟨x,s,first,(early_wallet pos (none first)).mp mem⟩
  exact .inr ⟨x,s,last,mem⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Before
