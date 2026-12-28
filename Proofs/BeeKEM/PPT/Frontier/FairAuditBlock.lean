module

public import Proofs.BeeKEM.PPT.Frontier.FairRows
public import Proofs.BeeKEM.PPT.Frontier.FocusRowsAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private Phase.Private.Window Phase.Traffic
open Lottery.AddressSampler (rank)
open IdealSecret (Bits)

variable {A : Type} {enc : A ↪ Word} {M Q : Nat}

section Block

variable {r s N : Nat → Nat} {z : Nat}

def fairBlock (s n b : Nat) (tape : Word) : Word :=
  let base := 2 ^ s
  let extra := ofBits tape % (2 ^ (s*n))
  BitString.lowBits s (extra / base^b % base)

theorem fairPick_value {w n : Nat} (v : Fin (w^n)) (b : Fin (n*1)) :
    (Sampler.pick v b).val = v.val / w^b.val % w := by
  change v.val / w^(b.val/1) % w = _
  rw [Nat.div_one]

theorem fairTicket_value (a : Fin (count (Extra.width r (Sampler.bitsFor s N)) z)) :
    (Sampler.ticket r s N z a.val).2.val = a.val % 2^(s z * N z) := by
  unfold Sampler.ticket Extra.unpack
  simp only [Nat.mod_eq_of_lt a.isLt]
  rfl

theorem fairBlock_value (a : Fin (count (Extra.width r (Sampler.bitsFor s N)) z))
    (b : Fin (N z*1)) :
    fairBlock (s z) (N z) b.val (toss a) =
      List.ofFn ((rank (s z)).symm (Sampler.pick (Sampler.ticket r s N z a.val).2 b)) := by
  have id : ofBits (toss a) = a.val := by
    rw [toss, rank_word, Equiv.apply_symm_apply]
  rw [← word_rank, fairPick_value, fairTicket_value a, fairBlock, id]

@[fun_prop] theorem fairBlock_time {s n b : A → Nat} {tape : A → Word}
    (hs : ComputableInPolyTime s enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun a ↦ fairBlock (s a) (n a) (b a) (tape a)) enc encBits := by
  have base := binary_two_pow.comp hs
  have extra := binary_mod' (bitsToNat.comp ht) (binary_two_pow.comp (unary_mul' hs hn))
  have quotient := binary_div' extra (binary_pow' base hb)
  exact Source.low_time.comp (hs.prod (binary_mod' quotient base))

end Block

def fairCandidate (m q : Nat) (v : Word) : MaskCode :=
  (bitTab (m+1) (readBit v),bitTab (q+1) fun i ↦ readBit v (m+1+i))

theorem fairCandidate_value (v : Bits (FairRows.width M Q)) :
    fairCandidate M Q (List.ofFn v) = maskBits (FairRows.flags M Q v) :=
  Prod.ext (bitTab_value (fun x ↦ readBit_ofFn v (FairRows.startIndex Q x)))
    (bitTab_value (fun i ↦ readBit_ofFn v (FairRows.rowIndex M i)))

@[fun_prop] theorem fairCandidate_time {m q : A → Nat} {v : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a ↦ fairCandidate (m a) (q a) (v a)) enc maskEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have prefixLen := unary_add' hm (.const 1)
  have w := hv.comp par
  unfold fairCandidate
  exact (bitTab_time prefixLen (readBit_time.comp (w.prod i))).prod
    (bitTab_time (unary_add' hq (.const 1))
      (readBit_time.comp (w.prod (unary_add' (prefixLen.comp par) i))))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
