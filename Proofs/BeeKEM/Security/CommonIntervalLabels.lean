module

public import Proofs.BeeKEM.Security.CommonIntervalGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grouping

open CoveringArray (Agrees)
open Finset

variable {m q k : Nat} {t : Transcript (User m)} {use : Access m}
    {i a : Slot q} {initial : User m → Bool} {x : Slot q → Bool}

abbrev Labels (q : Nat) := Slot q → Slot q

def grouped (initial : User m → Bool) (key : Labels q) : Grouping m q :=
  ⟨initial, Sum.inr ∘ key⟩

def admissible (q k : Nat) (t : Transcript (User m)) (initial : User m → Bool)
    (i : Slot q) : Bool :=
  (greatest q k t).row i && decide (∀ b, (rosterLeast t.dag t.log i).initial b = true →
    initial b = true)

theorem admissible_iff : admissible q k t initial i = true ↔
    (greatest q k t).row i = true ∧ ∀ b, RosterNeeds t.dag t.log i b → initial b = true := by
  rw [admissible, Bool.and_eq_true, decide_eq_true_eq]
  simp only [rosterLeast_initial]

def need (key : Labels q) (use : Access m) (t : Transcript (User m)) :=
  (liveRows q use t).image key

def deny (key : Labels q) (initial : User m → Bool) (k : Nat) (t : Transcript (User m)) :=
  (univ.filter fun i ↦ admissible q k t initial i = false).image key

def pins (key : Labels q) (initial : User m → Bool) (k : Nat) (use : Access m)
    (t : Transcript (User m)) :=
  need key use t ∪ deny key initial k t

def pattern (key : Labels q) (use : Access m) (t : Transcript (User m)) (a : Slot q) : Bool :=
  decide (a ∈ need key use t)

variable {key : Labels q}

theorem mem_need : a ∈ need key use t ↔ ∃ i, (least q use t).row i = true ∧ key i = a := by
  simp only [need, mem_image, mem_liveRows, least_row]

theorem mem_deny : a ∈ deny key initial k t ↔
    ∃ i, admissible q k t initial i = false ∧ key i = a := by
  simp only [deny, mem_image, mem_filter, mem_univ, true_and]

theorem valid_need (ok : ValidMask use k t ((grouped initial key).mask x))
    (req : a ∈ need key use t) : x a = true := by
  obtain ⟨i, must, rfl⟩ := mem_need.mp req
  exact (valid_iff_range.mp ok).1.2 i must

theorem valid_deny (ok : ValidMask use k t ((grouped initial key).mask x))
    (blocked : a ∈ deny key initial k t) : x a = false := by
  obtain ⟨i, bad, rfl⟩ := mem_deny.mp blocked
  apply Bool.eq_false_iff.mpr
  intro marked
  exact Bool.false_ne_true (bad.symm.trans (admissible_iff.mpr
    ⟨(valid_iff_range.mp ok).2.2.2 i marked, fun _ need ↦ ok.2.1.initial marked need⟩))

theorem agree_of_valid (ok : ValidMask use k t ((grouped initial key).mask x)) :
    Agrees (pins key initial k use t) (pattern key use t) x := by
  intro a pinned
  by_cases wanted : a ∈ need key use t
  · rw [valid_need ok wanted, pattern, decide_eq_true wanted]
  rw [valid_deny ok ((mem_union.mp pinned).resolve_left wanted), pattern, decide_eq_false wanted]

structure Separate (key : Labels q) (initial : User m → Bool) (k : Nat) (use : Access m)
    (t : Transcript (User m)) : Prop where
  first : ∀ b, initial b = true → (greatest q k t).initial b = true
  noConflict : Disjoint (need key use t) (deny key initial k t)
  crossing : ∀ i j, key i ∉ deny key initial k t → key j ∉ need key use t →
    RosterRow t.dag t.log i j → key i = key j

theorem Separate.valid_iff (group : Separate key initial k use t) :
    ValidMask use k t ((grouped initial key).mask x) ↔
      Agrees (pins key initial k use t) (pattern key use t) x := by
  refine ⟨agree_of_valid, fun agree ↦ ?_⟩
  have yes (a) (h : a ∈ need key use t) : x a = true :=
    (agree a (mem_union_left _ h)).trans (decide_eq_true h)
  have allowed (i) (on : x (key i) = true) : key i ∉ deny key initial k t := by
    intro bad
    have req := of_decide_eq_true ((agree _ (mem_union_right _ bad)).symm.trans on)
    exact disjoint_left.mp group.noConflict req bad
  have good (i) (on : x (key i) = true) : admissible q k t initial i = true :=
    Bool.eq_true_of_not_eq_false fun bad ↦ allowed i on (mem_deny.mpr ⟨_, bad, rfl⟩)
  refine ⟨fun i asked ↦ yes _ (mem_need.mpr ⟨i, least_target asked, rfl⟩), ?_,
    (greatest_wallet q k t).down group.first fun i on ↦ (admissible_iff.mp (good i on)).1⟩
  intro i on
  change x (key i) = true at on
  refine ⟨fun b leaf ↦ (admissible_iff.mp (good i on)).2 b ⟨i, .refl, leaf⟩, ?_⟩
  intro j edge
  change x (key j) = true
  by_cases req : key j ∈ need key use t
  · exact yes _ req
  rw [← group.crossing i j (allowed i on) req edge]
  exact on

theorem separate_iff :
    Separate key initial k use t ↔
      (grouped initial key).Stable k use t (pins key initial k use t) (pattern key use t) := by
  rw [stable_iff]
  refine ⟨fun group _ agree ↦ group.valid_iff.mpr agree, fun all ↦ ?_⟩
  have base := all _ (compatible _ _ (fun _ ↦ true))
  have sep : Disjoint (need key use t) (deny key initial k t) :=
    disjoint_left.mpr fun _ req bad ↦ Bool.false_ne_true
      ((valid_deny base bad).symm.trans (valid_need base req))
  refine ⟨(valid_iff_range.mp base).2.2.1, sep, ?_⟩
  intro i j allowed optional edge
  by_contra ne
  let select := fun a ↦ decide (a = key i)
  let v := extend (pins key initial k use t) (pattern key use t) select
  have high : v (key i) = true := by
    by_cases used : key i ∈ need key use t <;> simp [v, extend, select, pins, pattern, allowed, used]
  have low : v (key j) = false := by
    simp [v, extend, select, pattern, optional, Ne.symm ne]
  have ok := all v (compatible _ _ select)
  exact Bool.false_ne_true (low.symm.trans ((ok.2.1 i high).2 j edge))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grouping
