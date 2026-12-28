module

public import Proofs.BeeKEM.Security.CommonIntervalClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open Grouping (hi lo)
open Finset

variable {m q k d cut : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {key : Grouping.Labels q} {s on off : Finset (Slot q)}
    {v : Slot q → Bool} {i j : Slot q}

def suffix (key : Grouping.Labels q) (mark : User m → Bool) (cut : Nat) : Grouping m q :=
  ⟨mark, fun i ↦ if i.val < cut then .inl false else .inr (key i)⟩

theorem suffix_row :
    ((suffix key mark cut).mask v).row i = true ↔ cut ≤ i.val ∧ v (key i) = true := by
  by_cases old : i.val < cut
  · simp [suffix, Grouping.mask, old, old.not_ge]
  simp [suffix, Grouping.mask, old, Nat.le_of_not_gt old]

theorem suffix_eq (key : Grouping.Labels q) (mark : User m → Bool) (cut : Nat) (v : Slot q → Bool) :
    restrict mark cut ((Grouping.grouped (fun _ : User m ↦ true) key).mask v) =
      (suffix key mark cut).mask v := by
  refine congrArg₂ Mask.mk rfl (funext fun i ↦ ?_)
  by_cases old : i.val < cut <;>
    simp [suffix, Grouping.mask, Grouping.grouped, old]

theorem suffix_supports :
    (adjustedTemplate mark cut (Grouping.allUsers m key)).Supports k use t d ↔
      ∃ s v, s.card ≤ d ∧ (suffix key mark cut).Stable k use t s v := by
  have eq (j : Fin 1) :
      (adjustedTemplate mark cut (Grouping.allUsers m key)).Works k use t d j ↔
        ∃ s v, s.card ≤ d ∧ (suffix key mark cut).Stable k use t s v := by
    simp only [Template.Works, Grouping.stable_iff, adjustedTemplate, Grouping.allUsers,
      Grouping.single, Grouping.plan, Grouping.template, Function.comp_apply, suffix_eq]
  exact ⟨fun ⟨j, good⟩ ↦ (eq j).mp good, fun good ↦ ⟨0, (eq 0).mpr good⟩⟩

def enabled (key : Grouping.Labels q) (cut : Nat) (off : Finset (Slot q)) (i : Slot q) : Prop :=
  cut ≤ i.val ∧ key i ∉ off

def upper (key : Grouping.Labels q) (mark : User m → Bool) (cut : Nat) (off : Finset (Slot q)) :
    Mask m q :=
  (suffix key mark cut).mask (fun a ↦ decide (a ∉ off))

theorem upper_row : (upper key mark cut off).row i = true ↔ enabled key cut off i := by
  simp only [upper, suffix_row, decide_eq_true_eq, enabled]

structure Links (key : Grouping.Labels q) (mark : User m → Bool) (cut : Nat)
    (use : Access m) (t : Transcript (User m)) (on off : Finset (Slot q)) : Prop where
  apart : Disjoint on off
  target : ∀ i, Targets use t.log i → cut ≤ i.val ∧ key i ∈ on
  leaf : ∀ i, enabled key cut off i → ∀ b, RosterInitial t.dag t.log i b → mark b = true
  prior : ∀ i, enabled key cut off i → ∀ j, RosterRow t.dag t.log i j →
    cut ≤ j.val ∧ (key j ∈ on ∨ key i = key j)

theorem Links.stable (ok : Links key mark cut use t on off)
    (wallet : (upper key mark cut off).OutsideWallet t.log k) :
    (suffix key mark cut).Stable k use t (on ∪ off) (Grouping.choose on) := by
  rw [Grouping.stable_iff]
  intro x agree
  have yes (a) (mem : a ∈ on) : x a = true :=
    (agree a (mem_union_left _ mem)).trans (decide_eq_true mem)
  have active (r) (h : ((suffix key mark cut).mask x).row r = true) : enabled key cut off r := by
    obtain ⟨later, used⟩ := suffix_row.mp h
    exact ⟨later, fun bad ↦ disjoint_left.mp ok.apart
      (of_decide_eq_true ((agree _ (mem_union_right _ bad)).symm.trans used)) bad⟩
  refine ⟨?_, ?_, wallet.down (fun _ h ↦ h) (fun i h ↦ upper_row.mpr (active i h))⟩
  · intro r hit
    obtain ⟨later, need⟩ := ok.target r hit
    exact suffix_row.mpr ⟨later, yes _ need⟩
  · intro r used
    refine ⟨ok.leaf r (active r used), fun a edge ↦ ?_⟩
    obtain ⟨later, need | eq⟩ := ok.prior r (active r used) a edge
    · exact suffix_row.mpr ⟨later, yes _ need⟩
    exact suffix_row.mpr ⟨later, (congrArg x eq).symm.trans (suffix_row.mp used).2⟩

theorem suffix_of_stable (ok : (suffix key mark cut).Stable k use t s v) :
    ∃ on off, on ∪ off = s ∧ Links key mark cut use t on off ∧
      (upper key mark cut off).OutsideWallet t.log k := by
  let on := s.filter fun a ↦ v a = true
  let off := s.filter fun a ↦ v a = false
  have full : on ∪ off = s := by
    ext a
    cases eq : v a <;> simp [on, off, eq]
  have sep : Disjoint on off := by
    apply disjoint_left.mpr
    rintro a l r
    exact Bool.false_ne_true ((mem_filter.mp r).2.symm.trans (mem_filter.mp l).2)
  have high : hi s v = fun a ↦ decide (a ∉ off) := by
    funext a
    by_cases mem : a ∈ s <;> cases eq : v a <;> simp [hi, Grouping.extend, off, mem, eq]
  have low (r : Slot q) :
      ((suffix key mark cut).mask (lo s v)).row r = true ↔ cut ≤ r.val ∧ key r ∈ on := by
    by_cases mem : key r ∈ s <;> simp [suffix_row, lo, Grouping.extend, on, mem]
  unfold Grouping.Stable at ok
  rw [high] at ok
  obtain ⟨base, top, edges⟩ := ok
  refine ⟨on, off, full, ⟨sep, fun r hit ↦ (low r).mp (base.1 r hit), ?_, ?_⟩, top.2.2⟩
  · exact fun r act ↦ (top.2.1 r (upper_row.mpr act)).1
  · intro r act a edge
    rcases edges r (upper_row.mpr act) a edge with need | same
    · exact ((low a).mp need).imp_right Or.inl
    have later := (upper_row.mp ((top.2.1 r (upper_row.mpr act)).2 a edge)).1
    exact ⟨later, .inr (by simpa [suffix, Nat.not_lt.mpr act.1, Nat.not_lt.mpr later] using same)⟩

theorem suffix_iff :
    (adjustedTemplate mark cut (Grouping.allUsers m key)).Supports k use t d ↔
      ∃ on off, (on ∪ off).card ≤ d ∧ Links key mark cut use t on off ∧
        (upper key mark cut off).OutsideWallet t.log k := by
  rw [suffix_supports]
  constructor
  · rintro ⟨s, v, few, ok⟩
    obtain ⟨on, off, eq, links, wallet⟩ := suffix_of_stable ok
    exact ⟨_, _, eq.symm ▸ few, links, wallet⟩
  · rintro ⟨_, _, few, links, wallet⟩
    exact ⟨_, _, few, links.stable wallet⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
