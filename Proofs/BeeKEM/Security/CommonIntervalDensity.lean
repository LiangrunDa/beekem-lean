module

public import Proofs.BeeKEM.Security.CommonIntervalIdeal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value)
open Lottery.Retry (wire bits hits Dense)

variable {m q k a : Nat} {use : Access m} {t : Transcript (User m)}

abbrev Index (m q : Nat) := Fin (1 * 2^(m+1+(q+1)))

def encode (M : Mask m q) : Index m q :=
  finProdFinEquiv (0, (bits _).symm fun i ↦ value M ((wire m q).symm i))

abbrev decode (r : Index m q) : Mask m q := (Template.unrestricted m q).menu.mask r

@[simp] theorem decode_encode (M : Mask m q) : decode (encode M) = M := by
  have eq : Lottery.Retry.read m q (fun i ↦ value M ((wire m q).symm i)) = value M := by
    funext c
    simp [Lottery.Retry.read]
  simp only [decode, encode, Template.unrestricted, Template.menu, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, eq, mask_value]

@[simp] theorem encode_decode (r : Index m q) : encode (decode r) = r := by
  obtain ⟨⟨j, n⟩, rfl⟩ := finProdFinEquiv.surjective r
  have eq : (fun i ↦ value (mask (Lottery.Retry.read m q (bits _ n)))
      ((wire m q).symm i)) = bits _ n := by
    funext a
    simp [Lottery.Retry.read]
  simp only [decode, encode, Template.unrestricted, Template.menu,
    Equiv.symm_apply_apply, eq, Subsingleton.elim j 0]

abbrev accepted (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    Finset (Index m q) :=
  hits (Sample.check (Template.unrestricted m q).menu k use t)

theorem mem_accepted {r : Index m q} :
    r ∈ accepted q use k t ↔ ValidMask use k t (decode r) := by
  rw [accepted, hits]
  exact Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)).trans (fits_iff ..))

theorem accepted_card (pass : clear q use k t = true) :
    (accepted q use k t).card = (antichains q use k t).card := by
  apply Finset.card_bij' (fun r _ ↦ tips use k t (decode r)) (fun s _ ↦ encode (ideal use t s))
  · intro r _
    exact mem_antichains.mpr (tips_independent _ _ _ _)
  · intro s mem
    rw [mem_accepted, decode_encode]
    exact ideal_valid pass (mem_antichains.mp mem).1
  · intro r mem
    rw [ideal_tips (mem_accepted.mp mem), encode_decode]
  · intro s mem
    rw [decode_encode]
    exact tips_ideal (mem_antichains.mp mem)

theorem accepted_empty (miss : clear q use k t = false) : accepted q use k t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro r mem
  exact Bool.false_ne_true (miss.symm.trans (clear_iff.mpr ⟨_, mem_accepted.mp mem⟩))

theorem accepted_count (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    (accepted q use k t).card =
      if clear q use k t then (antichains q use k t).card else 0 := by
  cases h : clear q use k t
  · rw [accepted_empty h, Finset.card_empty]
    rfl
  · exact accepted_card h

theorem dense_iff :
    Dense a (Sample.check (Template.unrestricted m q).menu k use t) ↔
      clear q use k t = true ∧ 2^(m+1+(q+1)) ≤ a * (antichains q use k t).card := by
  change 1 * 2^(m+1+(q+1)) ≤ a * (accepted q use k t).card ↔ _
  rw [one_mul, accepted_count]
  cases clear q use k t <;> simp

theorem not_scarce_iff :
    ¬ Sample.scarce (Template.unrestricted m q).menu k use t a ↔
      clear q use k t = true ∧ 2^(m+1+(q+1)) ≤ a * (antichains q use k t).card :=
  not_not.trans dense_iff

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
