module

public import Proofs.BeeKEM.PPT.Frontier.NoticeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (Seat Card card cardEncoding)

variable {P : Nat → Suite} {bits m q r s : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {Y : Signal P q r s}

structure Fast (W : Wire P) (m : Nat → Nat) (Y : Signal P q r s) where
  width : ComputableInPolyTime s encUnary encUnary
  read : Card × Word → Word
  time : ComputableInPolyTime read (encProd cardEncoding encBits) encBits
  value : ∀ (t : Seat m q r) (ids : Wide.Slot (q t.z) → (P t.z).PK),
    read (card t,publicCode W t.z ids) = toss (r := s) (z := t.z) (Y t.z t.k t.a t.i ids)

theorem toss_join {z : Nat} (a : Fin (Phase.Private.count r z)) (j : Fin (2 ^ s z)) :
    toss (r := s) (z := z) j ++ toss a = toss (Extra.join r s z (a,j)) := by
  apply ofBits_injective_of_length_eq
  · simp only [List.length_append, toss, List.length_ofFn, Extra.width, Nat.add_comm]
  · simp only [ofBits_append, toss, List.length_ofFn, rank_word, Equiv.apply_symm_apply]
    rfl

def Fast.prints (p : Inputs S W m q r) (u : Fast W m Y) : Prints W m Y where
  width := u.width
  read x := u.read x ++ x.1.1.2
  time := by
    cases p
    exact bitsAppend u.time (ComputableInPolyTime.fst cardEncoding encBits).fst'.snd'
  value t ids := by
    rw [u.value]
    exact toss_join (s := s) t.a _

def defaultSignal (P : Nat → Suite) (q r s : Nat → Nat) : Signal P q r s :=
  fun z _ _ _ _ ↦ ⟨0,by positivity⟩

def defaultFast (p : Inputs S W m q r) (time : ComputableInPolyTime s encUnary encUnary) :
    Fast W m (defaultSignal P q r s) where
  width := time
  read x := BitString.lowBits (s x.1.1.1.1) 0
  time := by
    cases p
    have z := (ComputableInPolyTime.fst cardEncoding encBits).fst'.fst'.fst'
    exact Source.low_time.comp ((time.comp z).prod (.const 0))
  value t ids := by
    exact word_rank (w := s t.z) (defaultSignal P q r s t.z t.k t.a t.i ids)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice
