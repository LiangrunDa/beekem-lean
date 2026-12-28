module

public import Proofs.BeeKEM.Security.CommonIntervalLabelCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grouping

open CoveringArray (Agrees)
open Finset

variable {m q k d : Nat} {t : Transcript (User m)} {use : Access m} {i : Slot q}
    {key : Labels q} {on off : Finset (Slot q)} {initial : User m → Bool}

structure Branches (key : Labels q) (use : Access m) (t : Transcript (User m))
    (on off : Finset (Slot q)) : Prop where
  separate : Disjoint on off
  selected : ∀ i, Targets use t.log i → key i ∈ on
  prior : ∀ i j, key i ∉ off → RosterRow t.dag t.log i j → key j ∈ on ∨ key i = key j

theorem branches_of_parallel (separate : Disjoint on off)
    (selected : ∀ i, Targets use t.log i → key i ∈ on)
    (pair : ∀ i ∈ Pins.issued q t, key i ∉ off → ∀ j ∈ Pins.issued q t, key j ∉ on →
      key i ≠ key j → Concurrent t.dag (i.val+1) (j.val+1)) :
    Branches key use t on off := by
  refine ⟨separate, selected, fun i j live edge ↦ ?_⟩
  apply or_iff_not_imp_left.mpr
  intro optional
  by_contra diff
  obtain ⟨a, b, up, _, before, old, _⟩ := edge
  exact (pair i (Pins.mem_issued.mpr ⟨a, up⟩) live j
    (Pins.mem_issued.mpr ⟨b, old⟩) optional diff).2.2 before

def choose (on : Finset (Slot q)) (a : Slot q) : Bool := decide (a ∈ on)

theorem Branches.stable (branches : Branches key use t on off)
    (first : ∀ a, initial a = true → (greatest q k t).initial a = true)
    (allow : ∀ i, key i ∉ off → ∀ a, RosterInitial t.dag t.log i a → initial a = true)
    (rows : ∀ i ∈ Pins.issued q t, key i ∉ off → (greatest q k t).row i = true) :
    (grouped initial key).Stable k use t (on ∪ off) (choose on) := by
  rw [stable_iff]
  intro x agree
  have yes (j) (h : key j ∈ on) : x (key j) = true :=
    (agree _ (mem_union_left _ h)).trans (decide_eq_true h)
  have active (i) (h : x (key i) = true) : key i ∉ off :=
    fun out ↦ disjoint_left.mp branches.separate
      (of_decide_eq_true ((agree _ (mem_union_right _ out)).symm.trans h)) out
  refine ⟨fun j hit ↦ yes j (branches.selected j hit), ?_, ?_⟩
  · intro i mark
    refine ⟨allow i (active i mark), ?_⟩
    intro j edge
    rcases branches.prior i j (active i mark) edge with required | eq
    · exact yes j required
    exact (congrArg x eq).symm.trans mark
  · intro b s leak
    obtain ⟨init, later⟩ := greatest_wallet q k t b s leak
    exact ⟨fun mark ↦ init (first _ mark), fun i mark seen up ↦
      later i (rows i (Pins.mem_issued.mpr ⟨_, up⟩) (active i mark)) seen up⟩

theorem Branches.available (branches : Branches key use t on off)
    (hit : Targets use t.log i) : key i ∉ off :=
  disjoint_left.mp branches.separate (branches.selected i hit)

theorem Branches.received (branches : Branches key use t on off)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (hit : Targets use t.log i) (recv : ∀ j ∈ Pins.issued q t, key j ∉ off → Received t j) :
    (grouped (fun _ ↦ true) key).Stable k use t (on ∪ off) (choose on) := by
  have one := recv i (Pins.mem_issued.mpr hit.2) (branches.available hit)
  exact branches.stable (fun a _ ↦ one.initial log safe a)
    (fun _ _ _ _ ↦ rfl) fun j mem live ↦ (recv j mem live).wallet log safe

theorem Branches.late (branches : Branches key use t on off)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (hit : Targets use t.log i) (late : Select.Interval.Late t.log (i.val+1))
    (past : ∀ j ∈ Pins.issued q t, i.val+1 ∈ t.dag.past (j.val+1) → key j ∈ off) :
    (grouped (fun _ ↦ true) key).Stable k use t (on ∪ off) (choose on) :=
  branches.received log safe hit fun j mem active ↦
    Received.of_late hit.checkpoint late fun before ↦ active (past j mem before)

def Covers (key : Labels q) (use : Access m) (t : Transcript (User m)) (d : Nat) : Prop :=
  (∃ i : Slot q, Targets use t.log i) → ∃ on off,
    Branches key use t on off ∧ (on ∪ off).card ≤ d ∧
      ∀ j ∈ Pins.issued q t, key j ∉ off → Received t j

theorem covers_of_late (branches : Branches key use t on off)
    (few : (on ∪ off).card ≤ d) (pt : Timing.Checkpoint t.log (i.val+1))
    (late : Select.Interval.Late t.log (i.val+1))
    (past : ∀ j ∈ Pins.issued q t, i.val+1 ∈ t.dag.past (j.val+1) → key j ∈ off) :
    Covers key use t d :=
  fun _ ↦ ⟨on, off, branches, few, fun j mem active ↦
    Received.of_late pt late fun before ↦ active (past j mem before)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Grouping
