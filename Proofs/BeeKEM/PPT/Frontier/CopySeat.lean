module

public import Proofs.BeeKEM.PPT.Frontier.CopyClient

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (rank)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def seatWidth (bits m q r : Nat → Nat) (z : Nat) : Nat :=
  let rows := m z + 1 + (q z + 1)
  2 * r z + 1 + (2 * (rows * bits z) + rows)

theorem seatWidth_time (p : Inputs S W m q r) :
    ComputableInPolyTime (seatWidth bits m q r) encUnary encUnary := by
  have rows := unary_add' (unary_add' p.size.members (.const 1))
    (unary_add' p.size.queries (.const 1))
  exact unary_add' (unary_add' (unary_mul' (.const 2) p.size.privateBits) (.const 1))
    (unary_add' (unary_mul' (.const 2) (unary_mul' rows p.size.secret)) rows)

def seatWord (t u : Word) : Word := pair t u

@[fun_prop] theorem seatWord_time {A : Type} {enc : A ↪ Word} {t u : A → Word}
    (ht : ComputableInPolyTime t enc encBits) (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a ↦ seatWord (t a) (u a)) enc encBits :=
  pair_time ht hu

theorem seatWord_length (S : Setup P bits) (m q r : Nat → Nat) (z : Nat)
    (t : Fin (Phase.Private.count r z)) (u : Bank (P z) (m z) (q z)) :
    (seatWord (toss t) (encode S z u)).length = seatWidth bits m q r z := by
  simp only [seatWord, TreeStack.size_pair, toss, encode, arr, Cslib.Encoding.length_encList,
    List.length_ofFn, List.map_ofFn, Function.comp_def, encBits_apply, message,
    List.ofFn_const, List.sum_replicate, smul_eq_mul, seatWidth]

private theorem index_of_length (w : Word) (n : Nat) (len : w.length = n) :
    ∃ a : Fin (2 ^ n), List.ofFn ((rank n).symm a) = w := by
  subst n
  refine ⟨rank w.length w.get, ?_⟩
  rw [Equiv.symm_apply_apply, List.ofFn_get]

theorem seatIndex (S : Setup P bits) (m q r : Nat → Nat) (z : Nat)
    (t : Fin (Phase.Private.count r z)) (u : Bank (P z) (m z) (q z)) :
    ∃ a : Fin (Phase.Private.count (seatWidth bits m q r) z),
      toss a = seatWord (toss t) (encode S z u) :=
  index_of_length _ _ (seatWord_length S m q r z t u)

theorem extractor (p : Inputs S W m q r) :
    ∃ f : Nat × Word → Word × Word,
      ComputableInPolyTime f (encProd encUnary encBits) (encProd encBits encBits) ∧
        ∀ z (t : Fin (Phase.Private.count r z)) (u : Bank (P z) (m z) (q z)),
          f (z,seatWord (toss t) (encode S z u)) = (toss t,encode S z u) := by
  cases p
  have w := ComputableInPolyTime.snd encUnary encBits
  refine ⟨fun a ↦ (left a.2,right a.2), (left_time w).prod (right_time w), ?_⟩
  intro z t u
  simp only [seatWord, left_pair, right_pair]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
