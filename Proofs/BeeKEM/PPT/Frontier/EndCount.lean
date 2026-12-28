module

public import Proofs.BeeKEM.PPT.Frontier.FocusSecurity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def selectedCount (n : Nat) (p : Nat → Bool) : Nat :=
  (List.range n).countP p

theorem selectedCount_value {n : Nat} (p : Nat → Bool) (s : Finset (Fin n))
    (ok : ∀ i : Fin n, p i.val = true ↔ i ∈ s) : selectedCount n p = s.card := by
  have eq : ((List.range n).filter p).toFinset = s.image Fin.val := by
    ext i
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨lt, hit⟩
      exact ⟨⟨i,lt⟩, (ok ⟨i,lt⟩).mp hit, rfl⟩
    · rintro ⟨j, mem, rfl⟩
      exact ⟨j.isLt, (ok j).mpr mem⟩
  have distinct : ((List.range n).filter p).Nodup := List.nodup_range.filter p
  rw [selectedCount, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup distinct,
    eq, Finset.card_image_of_injective _ Fin.val_injective]

@[fun_prop] theorem selectedCount_time {A : Type} {enc : A ↪ Word} {n : A → Nat}
    {p : A → Nat → Bool} (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime (fun x : A × Nat ↦ p x.1 x.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ selectedCount (n x) (p x)) enc encUnary :=
  countPWithInput (unary_range' hn) hp

@[fun_prop] theorem twoPowWithin_time {A : Type} {enc : A ↪ Word} {n d : A → Nat}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x ↦ decide (2^(n x) ≤ d x)) enc encBool :=
  binary_le' (binary_two_pow.comp hn) (unary_to_binary.comp hd)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
