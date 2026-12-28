module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing

open Finset

variable {α : Type*} {p : α → α → Prop} {T L : Finset α} {G : Finset (α × α)} {d R : Nat}

variable [DecidableEq α]

theorem dual (T : Finset α) (trans : ∀ {a b u}, p a b → p b u → p a u) :
    ∃ L ⊆ T, Clear p L ∧ ∃ G, Matching p T G ∧ G.card = (T \ L).card := by
  classical
  let choices := T.powerset.filter (Clear p)
  have empty : ∅ ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ mem ↦ (notMem_empty _ mem).elim⟩
  obtain ⟨L,inside,best⟩ := choices.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨part,clear⟩ := mem_filter.mp inside
  have sub := mem_powerset.mp part
  have upper : ∀ J ⊆ T, Clear p J → J.card ≤ L.card :=
    fun J inc good ↦ best J (mem_filter.mpr ⟨mem_powerset.mpr inc,good⟩)
  obtain ⟨G,valid,le⟩ := matching_of_bound upper
  refine ⟨L,sub,clear,G,valid,le_antisymm (valid.le_sdiff trans clear) ?_⟩
  exact Nat.le_of_add_le_add_right ((card_sdiff_add_card_eq_card sub).le.trans le)

theorem bounded_iff (trans : ∀ {a b u}, p a b → p b u → p a u) :
    (∀ G, Matching p T G → G.card ≤ R) ↔
      ∃ L ⊆ T, Clear p L ∧ (T \ L).card ≤ R := by
  constructor
  · intro bound
    obtain ⟨L,sub,clear,G,matchG,size⟩ := dual (p := p) T trans
    exact ⟨L,sub,clear,size.ge.trans (bound G matchG)⟩
  rintro ⟨L,_,clear,le⟩ G ok
  exact (ok.le_sdiff trans clear).trans le

omit [DecidableEq α] in
theorem Matching.subset {G' : Finset (α × α)} (valid : Matching p T G)
    (sub : G' ⊆ G) : Matching p T G' :=
  ⟨valid.left.mono (coe_subset.mpr sub),valid.right.mono (coe_subset.mpr sub),
    fun _ mem ↦ valid.edges _ (sub mem)⟩

omit [DecidableEq α] in
theorem bounded_iff_no :
    (∀ G, Matching p T G → G.card ≤ R) ↔
      ¬ ∃ G, Matching p T G ∧ G.card = R+1 := by
  constructor
  · rintro bound ⟨G,ok,eq⟩
    exact Nat.not_succ_le_self _ (eq.ge.trans (bound G ok))
  intro no G ok
  by_contra! lt
  obtain ⟨J,sub,eq⟩ := exists_subset_card_eq (show R+1 ≤ G.card from lt)
  exact no ⟨J,ok.subset sub,eq⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing
