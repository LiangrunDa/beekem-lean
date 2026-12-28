module

public import Proofs.BeeKEM.PPT.Frontier.CopyPublic

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def auxWidth (S : Setup P bits) (m q r : Nat → Nat) :=
  Extra.width r (Extra.width (Training.width S m q) (Training.width S m q))

def auxIndex (S : Setup P bits) (m q r : Nat → Nat) (z : Nat)
    (t : Fin (Phase.Private.count r z)) (j l : Training.Draws S m q z) :
    Fin (Phase.Private.count (auxWidth S m q r) z) :=
  Extra.join r (Extra.width (Training.width S m q) (Training.width S m q)) z
    (t, Extra.join (Training.width S m q) (Training.width S m q) z (j,l))

def aux (p : Inputs S W m q r) (x : Nat × Word) : Word × Word × Word :=
  let z := x.1
  let n := Training.width S m q z
  let k := ofBits x.2 % 2^(n+n)
  (Training.recover (r z) (n+n) x.2,
    p.reserve.read (z,k / 2^n),p.reserve.read (z,k % 2^n))

theorem auxWidth_time (p : Inputs S W m q r) :
    ComputableInPolyTime (auxWidth S m q r) encUnary encUnary := by
  have n := Training.width_time p
  exact unary_add' p.size.privateBits (unary_add' n n)

theorem aux_time (p : Inputs S W m q r) :
    ComputableInPolyTime (aux p) (encProd encUnary encBits)
      (encProd encBits (encProd encBits encBits)) := by
  have z := ComputableInPolyTime.fst encUnary encBits
  have tape := ComputableInPolyTime.snd encUnary encBits
  have n := (Training.width_time p).comp z
  have block := unary_add' n n
  have base := binary_two_pow.comp n
  have k := binary_mod' (bitsToNat.comp tape) (binary_two_pow.comp block)
  have first := p.reserve.time.comp (z.prod (binary_div' k base))
  have second := p.reserve.time.comp (z.prod (binary_mod' k base))
  exact (Training.recover_time (p.size.privateBits.comp z) block tape).prod (first.prod second)

private theorem split_join (r s : Nat → Nat) (z : Nat)
    (t : Fin (Phase.Private.count r z)) (j : Fin (Phase.Private.count s z)) :
    (Extra.join r s z (t,j)).val / 2^(s z) = t.val ∧
    (Extra.join r s z (t,j)).val % 2^(s z) = j.val := by
  have h := (Extra.join r s z).symm_apply_apply (t,j)
  exact ⟨congrArg (fun u ↦ u.1.val) h,congrArg (fun u ↦ u.2.val) h⟩

theorem aux_value (p : Inputs S W m q r) (z : Nat) (t : Fin (Phase.Private.count r z))
    (j l : Training.Draws S m q z) :
    aux p (z,toss (auxIndex S m q r z t j l)) =
      (toss t,p.reserve.code z (Training.side S m q z j),
        p.reserve.code z (Training.side S m q z l)) := by
  let n := Training.width S m q
  let block := Extra.join n n z (j,l)
  let a := auxIndex S m q r z t j l
  have val : ofBits (toss a) = a.val := by
    rw [toss, rank_word, Equiv.apply_symm_apply]
  have out : a.val / 2^(n z+n z) = t.val ∧ a.val % 2^(n z+n z) = block.val :=
    split_join r (Extra.width n n) z t block
  have inner : block.val / 2^(n z) = j.val ∧ block.val % 2^(n z) = l.val :=
    split_join n n z j l
  have read (i : Training.Draws S m q z) :
      p.reserve.read (z,i.val) = p.reserve.code z (Training.side S m q z i) :=
    p.reserve.value z (i.cast (Training.width_pow S m q z))
  change aux p (z,toss a) = _
  simp only [aux, Training.recover, val]
  rw [out.1, out.2, inner.1, inner.2, read, read, word_rank]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
