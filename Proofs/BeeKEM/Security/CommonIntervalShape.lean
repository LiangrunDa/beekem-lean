module

public import Proofs.BeeKEM.Security.CommonIntervalOrder
public import Proofs.BeeKEM.Security.CommonSampleSparse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu

open Neighborhood (Coord value)
open Pins (Needs)

variable {m q w : Nat}

abbrev Place (m q : Nat) := Slot q ⊕ Coord m q ⊕ (Slot q × Coord m q)
abbrev Shape (m q : Nat) := Place m q → Bool

def size (m q : Nat) : Nat :=
  q+1 + (m+1+(q+1) + (q+1)*(m+1+(q+1)))

theorem shape_card (m q : Nat) : Fintype.card (Shape m q) = 2^(size m q) := by
  simp only [Shape, Place, Coord, Slot, User, size, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

def shape (q : Nat) (k : Nat) (use : Access m) (t : Transcript (User m)) : Shape m q
  | .inl i => target use t.log i
  | .inr (.inl a) => value (greatest q k t) a
  | .inr (.inr (i,b)) => decide (Needs t (.inr i) b)

def test (s : Shape m q) (M : Mask m q) : Bool :=
  decide ((∀ i, s (.inl i) = true → M.row i = true) ∧
    (∀ b, value M b = true → s (.inr (.inl b)) = true) ∧
    ∀ i b, s (.inr (.inr (i,b))) = true → M.row i = true → value M b = true)

theorem test_iff (k : Nat) (use : Access m) (t : Transcript (User m)) (M : Mask m q) :
    test (shape q k use t) M = true ↔ ValidMask use k t M := by
  rw [test, decide_eq_true_eq]
  simp only [shape, decide_eq_true_eq, target_iff]
  constructor
  · rintro ⟨wanted, upper, edges⟩
    have closed : M.Rostered t.dag t.log := by
      rw [Pins.rostered_iff]
      intro a b need mark
      cases a with
      | inl x =>
        obtain rfl := Pins.needs_user.mp need
        exact mark
      | inr i => exact edges i b need mark
    exact ⟨wanted, closed, (sub_greatest_iff closed).mp (Pins.sub_iff.mpr upper)⟩
  · intro ok
    exact ⟨ok.1, Pins.sub_iff.mp (valid_iff_range.mp ok).2.2, fun _ _ edge ↦
      edge.forces ok.2.1⟩

theorem test_eq (C : Menu m q w) (k : Nat) (use : Access m) (t : Transcript (User m)) :
    (fun j ↦ test (shape q k use t) (C.mask j)) = Sample.check C k use t := by
  funext j
  rw [Bool.eq_iff_iff, test_iff, Sample.check, fits_iff]

theorem checks_finite (C : Menu m q w) :
    ∃ s : Finset (Fin w → Bool), s.card ≤ 2^(size m q) ∧
      ∀ k use t, Sample.check C k use t ∈ s := by
  refine ⟨Finset.univ.image (fun a : Shape m q ↦ fun j ↦ test a (C.mask j)),
    Finset.card_image_le.trans_eq ?_, fun k use t ↦ ?_⟩
  · rw [Finset.card_univ, shape_card]
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, test_eq C k use t⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu
