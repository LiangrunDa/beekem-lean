module

public import Proofs.BeeKEM.Security.CommonIntervalBinaryCount
public import Proofs.BeeKEM.Security.CommonIntervalLogarithmic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open Neighborhood (Coord value)
open Lottery.Retry (wire)
open Binary (Assignment ByBit PairwiseTest)

variable {m q k d a L w : Nat} {t : Transcript (User m)} {use : Access m}

namespace Binary

def permitted (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    Finset (Assignment (Coord m q)) :=
  Finset.univ.filter fun x ↦ fits use k t (Pins.mask x)

theorem mem_permitted {x : Assignment (Coord m q)} :
    x ∈ permitted q use k t ↔ ValidMask use k t (Pins.mask x) := by
  rw [permitted, Finset.mem_filter, and_iff_right (Finset.mem_univ _), fits_iff]

theorem permitted_iff {x : Assignment (Coord m q)} :
    x ∈ permitted q use k t ↔
    (∀ i, value (least q use t) i = true → x i = true) ∧
    (∀ i j, Pins.Needs t i j → x i = true → x j = true) ∧
    (∀ i, x i = true → value (greatest q k t) i = true) := by
  simp only [mem_permitted, valid_iff_range, Pins.sub_iff, Pins.rostered_iff,
    Pins.value_mask]

theorem permitted_test (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    PairwiseTest (permitted q use k t) := by
  intro v bad _
  rw [permitted_iff] at bad
  by_cases low : ∀ i, value (least q use t) i = true → v i = true
  · by_cases high : ∀ i, v i = true → value (greatest q k t) i = true
    · have edge : ¬ ∀ i j, Pins.Needs t i j → v i = true → v j = true :=
        fun edges ↦ bad ⟨low, edges, high⟩
      push Not at edge
      obtain ⟨i, j, dep, marked, missing⟩ := edge
      refine ⟨i, j, fun x hx eq same ↦ missing ?_⟩
      exact same.symm.trans ((permitted_iff.mp hx).2.1 i j dep (eq.trans marked))
    push Not at high
    obtain ⟨i, marked, forbidden⟩ := high
    exact ⟨i, i, fun _ hx eq _ ↦ forbidden ((permitted_iff.mp hx).2.2 i (eq.trans marked))⟩
  push Not at low
  obtain ⟨i, wanted, missed⟩ := low
  exact ⟨i, i, fun _ hx eq _ ↦ missed (eq.symm.trans ((permitted_iff.mp hx).1 i wanted))⟩

end Binary

namespace Template

variable (F : Template m q L w)

def Wired : Prop := ∀ j, ByBit (fun x ↦ value (F.build j x))

def accepted (k : Nat) (use : Access m) (t : Transcript (User m)) (j : Fin L) :
    Finset (Assignment (Fin w)) :=
  Finset.univ.filter fun x ↦ fits use k t (F.build j x)

variable {F} {j : Fin L} {x : Assignment (Fin w)}

theorem accepted_iff : x ∈ F.accepted k use t j ↔ ValidMask use k t (F.build j x) := by
  rw [accepted, Finset.mem_filter, and_iff_right (Finset.mem_univ _), fits_iff]

theorem wired_layout (f : Fin L → Lottery.Sharing.Layout m q) (pos : 0 < L) :
    (layout f pos).Wired := by
  intro j b
  cases eq : (f j).switch b with
  | none =>
    refine ⟨wire m q b, fun y z _ ↦ ?_⟩
    simp only [layout, Pins.value_mask, Lottery.Sharing.Layout.read, eq]
  | some i =>
    refine ⟨wire m q i, fun y z same ↦ ?_⟩
    simp only [layout, Pins.value_mask, Lottery.Sharing.Layout.read, eq, Lottery.Retry.read, same]
    rfl

theorem wired_unrestricted (m q : Nat) : (unrestricted m q).Wired := by
  intro _ b
  exact ⟨wire m q b, fun _ _ same ↦ by simpa only [unrestricted, Pins.value_mask, Lottery.Retry.read] using same⟩

theorem Wired.pair (wires : F.Wired) (k : Nat) (use : Access m) (t : Transcript (User m))
    (j : Fin L) : PairwiseTest (F.accepted k use t j) := by
  apply (Binary.permitted_test q use k t).pull (wires j)
  intro x
  rw [accepted_iff, Binary.mem_permitted, Pins.mask_value]

theorem Wired.works (wires : F.Wired)
    (rich : 2^w ≤ a * (F.accepted k use t j).card) : F.Works k use t (Pins.pinBudget a) j := by
  have dense : 2^Fintype.card (Fin w) ≤ a * (F.accepted k use t j).card := by
    rwa [Fintype.card_fin]
  obtain ⟨s, v, valid, size⟩ := (wires.pair k use t j).cube dense
  exact ⟨s, v, Nat.le_log_of_pow_le (by decide) size, fun x ok ↦ accepted_iff.mp (valid x ok)⟩

end Template
end Proofs.BeeKEM.Security.Live.Wide.Select.Common
