module

public import Proofs.BeeKEM.Security.CommonIntervalTiming

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open Neighborhood (Coord value)
open Lottery.Retry (wire)
open CoveringArray (Agrees)

variable {m q k d : Nat} {t : Transcript (User m)} {use : Access m} {M R : Mask m q}
  {s : Finset (Coord m q)} {x : User m} {i : Slot q} {init : User m → Bool}

theorem ValidMask.change_initial (ok : ValidMask use k t R)
    (sub : ∀ b, R.initial b = true → init b = true)
    (upper : ∀ b, init b = true → (greatest q k t).initial b = true) :
    ValidMask use k t ⟨init, R.row⟩ := by
  refine ⟨ok.1, ?_, ?_⟩
  · intro j active
    have closed := ok.2.1 j active
    exact ⟨fun b need ↦ sub b (closed.1 b need), closed.2⟩
  · exact fun b v leak ↦ ⟨fun h ↦ greatest_initial.mp (upper b h) _ leak,
      (ok.2.2 b v leak).2⟩

namespace Pins

def frozenRows (s : Finset (Coord m q)) : Finset (Slot q) :=
  Finset.univ.filter fun j ↦ Sum.inr j ∉ s

theorem frozen_iff : i ∈ frozenRows s ↔ Sum.inr i ∉ s := by
  simp [frozenRows]

theorem base_initial (ok : ValidMask use k t M)
    (marked : ∀ a ∈ s, a ∈ touched q t.log → value M a = true)
    (yes : base use t s (.inl x) = true) : M.initial x = true := by
  rcases base_iff.mp yes with low | ⟨a, ha, ne, dep⟩
  · exact (valid_iff_range.mp ok).1.1 x low
  · exact dep.forces ok.2.1 (marked a ha (dep.touched ne).1)

theorem Independent.rows (free : Independent use k t s) (ok : ValidMask use k t M)
    (marked : ∀ a ∈ s, a ∈ touched q t.log → value M a = true)
    {r : Slot q → Bool} (agree : ∀ j ∈ frozenRows s, r j = base use t s (.inr j)) :
    ValidMask use k t ⟨M.initial, r⟩ := by
  let S : Mask m q := ⟨fun b ↦ base use t s (.inl b), r⟩
  have valid : ValidMask use k t S := by
    apply free.enough (clear_iff.mpr ⟨_, ok⟩)
    rintro (b | j) mem
    · exact rfl
    · exact agree j (frozen_iff.mpr (Finset.mem_compl.mp mem))
  exact valid.change_initial (fun _ ↦ base_initial ok marked) (valid_iff_range.mp ok).2.2.1

end Pins

namespace Template

def presets (q : Nat) (init : User m → Bool) : Fin 1 → Lottery.Sharing.Layout m q :=
  fun _ ↦ ⟨Sum.elim init (fun _ ↦ false), Sum.elim (fun _ ↦ none) (fun j ↦ some (.inr j))⟩

def preset (q : Nat) (init : User m → Bool) : Template m q 1 (m+1+(q+1)) :=
  layout (presets q init) (Nat.succ_pos _)

theorem preset_eq (x : Fin (m+1+(q+1)) → Bool) :
    (preset q init).build 0 x = ⟨init, fun j ↦ x (wire m q (.inr j))⟩ := by
  apply congrArg₂ Mask.mk
  · rfl
  · funext j
    simp [presets, Lottery.Sharing.Layout.read, Lottery.Retry.read]

theorem preset_supports (free : Pins.Independent use k t s) (ok : ValidMask use k t M)
    (marked : ∀ a ∈ s, a ∈ Pins.touched q t.log → value M a = true)
    (few : (Pins.frozenRows s).card ≤ d) :
    (preset q M.initial).Supports k use t d := by
  refine ⟨0, (Pins.frozenRows s).image (fun j ↦ wire m q (.inr j)),
    fun l ↦ Pins.base use t s ((wire m q).symm l), Finset.card_image_le.trans few, ?_⟩
  intro x agree
  rw [preset_eq]
  apply free.rows ok marked
  intro j mem
  have eq := agree _ (Finset.mem_image_of_mem (fun j ↦ wire m q (.inr j)) mem)
  simpa only [Equiv.symm_apply_apply] using eq

theorem preset_not_scarce (free : Pins.Independent use k t s) (ok : ValidMask use k t M)
    (marked : ∀ a ∈ s, a ∈ Pins.touched q t.log → value M a = true)
    (few : (Pins.frozenRows s).card ≤ d) :
    ¬ Sample.scarce (preset q M.initial).menu k use t (2^d) := by
  simpa only [one_mul] using (preset_supports free ok marked few).not_scarce

end Template
end Proofs.BeeKEM.Security.Live.Wide.Select.Common
