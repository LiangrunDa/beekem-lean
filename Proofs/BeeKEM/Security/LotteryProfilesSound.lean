module

public import Proofs.BeeKEM.Security.LotteryProfiles

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)

variable (F : Profiles m q L) (d k : Nat) (i : Slot q) (t : Transcript (User m))

theorem sound : Sound (design F d k) := by
  intro j r tr _ score ok chosen
  let z : Fin L × Fin (size m q d) := finProdFinEquiv.symm r
  have clear := ((test_iff F d k tr).mp ok).1
  apply Pins.enough ((clear_iff tr).mp clear j score) ((F j z.1).read
    (fun c ↦ seedEquiv m q d z.2 (.inl c)))
  obtain ⟨picked,hit⟩ := Bool.and_eq_true _ _ |>.mp chosen
  have select : (List.finRange L).find? (eligible F d k j tr) = some z.1 :=
    of_decide_eq_true picked
  have yes := List.find?_some select
  unfold eligible at yes
  have fits := (Bool.and_eq_true _ _ |>.mp yes).2
  exact (F j z.1).matched _ _ fits (CoveringArray.agrees_of_hit hit)

theorem factor (m q L d : Nat) : L * size m q d = copies m q * (L * 2 ^ d) := by
  rw [Lottery.factor]
  ring

def individual (m q : Nat) : Profiles m q 1 :=
  fun _ _ ↦ ⟨fun _ ↦ false,some⟩

theorem identity_test : test (individual m q) d k t = (Pins.guess m q d k).ok t := by
  apply Bool.eq_iff_iff.mpr
  rw [test_iff]
  change _ ↔ (clear q k t && sparse d k (Pins.positions k) t) = true
  rw [Bool.and_eq_true, sparse_iff]
  refine and_congr_right' (forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_)
  have need : ∀ a, ((individual m q j a).need (Pins.positions k j t)) = Pins.positions k j t := by
    intro a
    ext c
    simp [Layout.mem, individual]
  constructor
  · rintro ⟨a,h,_⟩
    rwa [need a] at h
  · intro le
    refine ⟨0,by rw [need]; exact le, value (reference m q j t),?_⟩
    intro a _
    simp [Layout.read, individual]

def preset (T : Slot q → Fin L → Mask m q) : Profiles m q L :=
  fun j a ↦ ⟨value (T j a), fun _ ↦ none⟩

theorem preset_iff (T : Slot q → Fin L → Mask m q) (a : Fin L) :
    Accepts (preset T) d k i t a ↔ CoveringArray.Agrees (Pins.positions k i t)
      (value (reference m q i t)) (value (T i a)) := by
  have empty : ((preset T i a).need (Pins.positions k i t)) = ∅ := by
    ext c
    simp [Layout.mem, preset]
  rw [Accepts, empty]
  simp only [Finset.card_empty, Nat.zero_le, true_and]
  exact ⟨fun ⟨_,h⟩ ↦ h, fun h ↦ ⟨fun _ ↦ false,h⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing
