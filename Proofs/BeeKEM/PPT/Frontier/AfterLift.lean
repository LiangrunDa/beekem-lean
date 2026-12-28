module

public import Proofs.BeeKEM.PPT.Frontier.AfterBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.After

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Lottery.AddressSampler (rank)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (Seat card cardEncoding)
open Porch (breadth codeMask)

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}

def lift (G : Moving.Plans m q L r) : Moving.Plans m q L (Extra.width r (breadth m)) :=
  fun z k a i ↦
    let v := (Extra.join r (breadth m) z).symm a
    let f := (rank (breadth m z)).symm v.2
    let B := G z k v.1 i
    ⟨fun j ↦ { B.policy j with initial := fun u ↦ f u && (B.policy j).initial u },
      fun _ _ ↦ false⟩

theorem lift_initial (G : Moving.Plans m q L r) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (f : User (m z) → Bool) (j : Fin (L z)) :
    ((Notice.branch (lift G) z k a i (codeMask f)).policy j).initial =
      fun u ↦ f u && ((G z k a i).policy j).initial u := by
  simp only [Notice.branch, lift, Equiv.symm_apply_apply]
  rw [show (rank (breadth m z)).symm (codeMask f) = f from
    (rank (m z + 1)).symm_apply_apply f]

theorem lift_at (G : Moving.Plans m q L r) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (f : User (m z) → Bool) (j : Fin (L z)) (t : Transcript (User (m z))) :
    ((Notice.branch (lift G) z k a i (codeMask f)).policy j).atLog t =
      restrict f (((G z k a i).policy j).atLog t) := by
  simp only [Notice.branch, lift, Equiv.symm_apply_apply]
  rw [show (rank (breadth m z)).symm (codeMask f) = f from
    (rank (m z + 1)).symm_apply_apply f]
  rfl

def priorSeat (t : Seat m q (Extra.width r (breadth m))) : Seat m q r :=
  ⟨t.z,t.k,((Extra.join r (breadth m) t.z).symm t.a).1,t.i,t.j,t.b⟩

def originalLabel (m r : Nat → Nat) (x : Moving.Label) : Moving.Label :=
  let z := x.1.1.1.1
  let old := BitString.lowBits (r z) (ofBits x.1.1.2 / 2 ^ breadth m z)
  (((x.1.1.1,old),x.1.2),x.2)

theorem originalLabel_time (p : Inputs S W m q r) :
    ComputableInPolyTime (originalLabel m r) Moving.labelEnc Moving.labelEnc := by
  have c := ComputableInPolyTime.fst cardEncoding encUnary
  have z := c.fst'.fst'.fst'
  have base := binary_two_pow.comp (unary_add' (p.size.members.comp z) (.const 1))
  have old := Source.low_time.comp ((p.size.privateBits.comp z).prod
    (binary_div' (bitsToNat.comp c.fst'.snd') base))
  exact ((c.fst'.fst'.prod old).prod c.snd').prod (ComputableInPolyTime.snd cardEncoding encUnary)

theorem originalLabel_value (t : Seat m q (Extra.width r (breadth m))) (j : Nat) :
    originalLabel m r (card t,j) = (card (priorSeat t),j) := by
  have ix : t.a.val / 2 ^ breadth m t.z = (priorSeat t).a.val := rfl
  simp only [originalLabel, card, toss, rank_word, Equiv.apply_symm_apply, ix]
  rw [word_rank (w := r t.z) (priorSeat t).a]
  rfl

variable {G : Moving.Plans m q L r}

def lift_print (p : Inputs S W m q r) (v : Moving.Printed G) : Moving.Printed (lift G) where
  count := v.count
  initial x :=
    let n := breadth m x.1.1.1.1
    let allow := x.1.1.2.take n
    let old := v.initial (originalLabel m r x)
    bitTab n fun i ↦ readBit allow i && readBit old i
  initTime := by
    have c := ComputableInPolyTime.fst cardEncoding encUnary
    have n := unary_add' (p.size.members.comp c.fst'.fst'.fst') (.const 1)
    have allow := take_time c.fst'.snd' n
    have old := v.initTime.comp (originalLabel_time p)
    have x := ComputableInPolyTime.fst Moving.labelEnc encUnary
    have i := ComputableInPolyTime.snd Moving.labelEnc encUnary
    refine bitTab_time n ?_
    exact bool_and' (readBit_time.comp ((allow.comp x).prod i))
      (readBit_time.comp ((old.comp x).prod i))
  initValue t j := by
    rw [originalLabel_value, v.initValue (priorSeat t) j]
    simp only [card, Porch.take_extra]
    rw [toss]
    apply bitTab_value
    intro i
    rw [readBit_ofFn, readBit_ofFn (Moving.policy G (priorSeat t) j).initial i]
    rfl
  read x := v.read (originalLabel m r x.1,x.2)
  readTime := v.readTime.comp
    (((originalLabel_time p).comp (ComputableInPolyTime.fst Moving.labelEnc encBits)).prod
      (ComputableInPolyTime.snd Moving.labelEnc encBits))
  readValue t j tr good := by
    rw [originalLabel_value]
    exact v.readValue (priorSeat t) j tr good
  test _ := false
  testTime := .const false
  testValue _ _ _ _ := rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.After
