module

public import Proofs.BeeKEM.PPT.Frontier.LearnKit

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Training

variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

abbrev extra (S : Setup P bits) (m q N : Nat → Nat) := Sampler.bitsFor (width S m q) N
abbrev tape (S : Setup P bits) (m q r N : Nat → Nat) := Extra.width r (extra S m q N)
abbrev size (N : Nat → Nat) (z : Nat) := N z * (2*2)

theorem extra_time (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (extra S m q N) encUnary encUnary :=
  unary_mul' (width_time p) time

def inputs (p : Inputs S W m q r) (time : ComputableInPolyTime N encUnary encUnary) :
    Inputs S W m q (tape S m q r N) :=
  ⟨{ p.size with privateBits := unary_add' p.size.privateBits (extra_time p time) },
    p.program,p.good,p.coin⟩

def boxes (b : Boxes p) (time : ComputableInPolyTime N encUnary encUnary) :
    Boxes (inputs p time) := ⟨b.encrypt,b.time,b.ok⟩

abbrev label (S : Setup P bits) (m q r N : Nat → Nat) (z : Nat)
    (a : Fin (Phase.Private.count (tape S m q r N) z)) :=
  Sampler.ticket r (width S m q) N z a.val

abbrev draw (S : Setup P bits) (m q r N : Nat → Nat) (z : Nat)
    (a : Fin (Phase.Private.count (tape S m q r N) z)) (j : Fin (N z)) : Draws S m q z :=
  finFunctionFinEquiv.symm (label S m q r N z a).2 j

theorem block_value (a : Fin (Phase.Private.count (tape S m q r N) z)) (j : Fin (N z)) :
    Inspect.fairBlock (width S m q z) (N z) j.val (toss a) =
      List.ofFn ((rank _).symm (draw S m q r N z a j)) := by
  let b := j.cast (Nat.mul_one (N z)).symm
  have index : (finProdFinEquiv.symm b : Fin (N z) × Fin 1).1 = j := Fin.ext (Nat.div_one _)
  have eq := Inspect.fairBlock_value (r := r) (s := width S m q) (N := N) a b
  rw [Sampler.pick,index] at eq
  exact eq

def recover (l n : Nat) (t : Word) := BitString.lowBits l (ofBits t / 2^n)

theorem recover_time {l n : A → Nat} {t : A → Word}
    (hl : ComputableInPolyTime l enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun x ↦ recover (l x) (n x) (t x)) enc encBits :=
  Source.low_time.comp (hl.prod (binary_div' (bitsToNat.comp ht) (binary_two_pow.comp hn)))

theorem recover_value (a : Fin (Phase.Private.count (tape S m q r N) z)) :
    recover (r z) (extra S m q N z) (toss a) =
      toss (label S m q r N z a).1 := by
  have index : (label S m q r N z a).1.val = a.val / 2^(extra S m q N z) := by
    simp only [label,Sampler.ticket,Extra.unpack,Nat.mod_eq_of_lt a.isLt]
    rfl
  rw [recover,toss,rank_word,Equiv.apply_symm_apply,← index,word_rank]
  rfl

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
