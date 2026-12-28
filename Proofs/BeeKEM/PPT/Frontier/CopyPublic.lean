module

public import Proofs.BeeKEM.PPT.Frontier.CopyBank

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {D : Phase.Private.Original P bits m σ r}

def independent (S : Setup P bits) (q : Nat → Nat) (D : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m σ (Extra.width r (Training.width S m q)) :=
  fun z a ↦
    let i := Extra.unpack r (Training.width S m q) z a.val
    let s := Training.side S m q z i.2
    let c := Extra.expand (Training.width S m q) D z a
    {c with value := actor (bank (Varying.positive q z) s.1.1.1) c.value}

theorem independent_join (S : Setup P bits) (q : Nat → Nat)
    (D : Phase.Private.Original P bits m σ r) (z : Nat) (t : Fin (Phase.Private.count r z))
    (j : Fin (2 ^ Training.width S m q z)) :
    (independent S q D z (Extra.join r (Training.width S m q) z (t,j))).value =
      actor (bank (Varying.positive q z) (Training.side S m q z j).1.1.1) (D z t).value := by
  simp only [independent, Extra.expand, Extra.unpack_join]

def independentData (p : Inputs S W m q r) (x : Nat × Word) : Word × Word :=
  let z := x.1
  let l := Training.width S m q z
  let s := p.reserve.read (z, ofBits x.2 % 2^l)
  (Training.recover (r z) l x.2, mixCode (m z) (q z) (Varying.height q z) 0 s s)

theorem independentData_time (p : Inputs S W m q r) :
    ComputableInPolyTime (independentData p) (encProd encUnary encBits) (encProd encBits encBits) := by
  have z := ComputableInPolyTime.fst encUnary encBits
  have tape := ComputableInPolyTime.snd encUnary encBits
  have l := (Training.width_time p).comp z
  have j := binary_mod' (bitsToNat.comp tape) (binary_two_pow.comp l)
  have s := p.reserve.time.comp (z.prod j)
  have rows := mixCode_time (p.size.members.comp z) (p.size.queries.comp z) (p.size.height.comp z)
    (.const 0) s s
  exact (Training.recover_time (p.size.privateBits.comp z) l tape).prod rows

theorem independentData_value (p : Inputs S W m q r) (z : Nat)
    (t : Fin (Phase.Private.count r z)) (j : Fin (2 ^ Training.width S m q z)) :
    independentData p (z,toss (Extra.join r (Training.width S m q) z (t,j))) =
      (toss t,encode S z (bank (Varying.positive q z) (Training.side S m q z j).1.1.1)) := by
  let a := Extra.join r (Training.width S m q) z (t,j)
  have split : (t.val,j.val) =
      (a.val / 2^(Training.width S m q z),a.val % 2^(Training.width S m q z)) := by
    have h := (Extra.join r (Training.width S m q) z).symm_apply_apply (t,j)
    exact congrArg (fun u ↦ (u.1.val,u.2.val)) h.symm
  have val : ofBits (toss a) = a.val := by
    rw [toss, rank_word, Equiv.apply_symm_apply]
  have src : p.reserve.read (z,j.val) = p.reserve.code z (Training.side S m q z j) :=
    p.reserve.value z (j.cast (Training.width_pow S m q z))
  obtain ⟨hi,hj⟩ := Prod.mk.inj split
  change independentData p (z,toss a) = _
  simp only [independentData, Training.recover, val, ← hi, ← hj, src, mixCode_value,
    tableFor, mix_zero, word_rank]
  rfl

theorem independent_client (p : Inputs S W m q r) (a : RawClient (channel S W m) q D) :
    RawClient (channel S W m) q (independent S q D) := by
  obtain ⟨driver,bound,time,poly,run⟩ := realizes p a (independentData_time p)
  refine ⟨driver,bound,time,poly,?_⟩
  intro z x
  obtain ⟨⟨t,j⟩,rfl⟩ := (Extra.join r (Training.width S m q) z).surjective x
  rw [independent_join]
  exact run z t _ _ (independentData_value p z t j)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
