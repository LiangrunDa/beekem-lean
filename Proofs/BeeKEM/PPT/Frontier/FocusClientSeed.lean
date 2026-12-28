module

public import Proofs.BeeKEM.PPT.Frontier.ClientLast
public import Proofs.BeeKEM.Security.PhasePrivateSinglePlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open TreeStack (size_pair size_unary)
open ClientView (ctr)
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

variable {N : Nat}

def replies (n Q : Nat) (tail : Word) : Word :=
  tab Q fun i ↦ bitTab n fun j ↦ readBit tail (i + Q*j)

@[fun_prop] theorem replies_time {n q : A → Nat} {tail : A → Word}
    (hn : ComputableInPolyTime n enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (ht : ComputableInPolyTime tail enc encBits) :
    ComputableInPolyTime (fun a ↦ replies (n a) (q a) (tail a)) enc encBits := by
  have base := ComputableInPolyTime.fst enc encUnary
  have pair := ComputableInPolyTime.fst (encProd enc encUnary) encUnary
  have x := base.comp pair
  have i := (ComputableInPolyTime.snd enc encUnary).comp pair
  have j := ComputableInPolyTime.snd (encProd enc encUnary) encUnary
  have cell := readBit_time.comp ((ht.comp x).prod (unary_add' i (unary_mul' (hq.comp x) j)))
  exact tab_time hq (bitTab_time (hn.comp base) cell)

theorem replies_value (d : Phase.Seed n N Q) :
    replies n Q (BitString.lowBits (n*Q) d.modNat.val) =
      arr (fun i ↦ List.ofFn ((Phase.ticket n N Q d).2 i)) := by
  unfold replies
  rw [word_rank]
  apply tab_eq
  intro i
  apply bitTab_value
  intro j
  exact readBit_ofFn ((rank (n*Q)).symm d.modNat) (finProdFinEquiv (j,i))

def control (M Q k : Nat) (seg : Phase.Meter.Segment (Q+1)) (p : Fin (Q+1) → Bits n) : Word :=
  pair (ClientLast.config M Q k)
    (pair (unaryWord seg.lo) (pair (unaryWord seg.hi) (arr fun i ↦ List.ofFn (p i))))

def split (bits m q r : Nat → Nat) (z k : Nat) (tape : Word) : Word :=
  let Q := q z + 1
  let h := bits z * Q
  let w := 2 ^ (Nat.clog 2 Q + h)
  let a := ofBits tape
  let d := a % w
  let pos := d / 2^h
  let lo := min Q pos
  let hi := min Q (pos+1)
  let tail := BitString.lowBits h (d % 2^h)
  let cfg := ClientLast.config (m z) (q z) (Phase.cap Q (clipped q z k))
  pair (BitString.lowBits (r z) (a / w)) (pair cfg
    (pair (unaryWord lo) (pair (unaryWord hi) (replies (bits z) Q tail))))

@[fun_prop] theorem split_time (sz : Sizes S m q r) {z k : A → Nat} {tape : A → Word}
    (hz : ComputableInPolyTime z enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun x ↦ split bits m q r (z x) (k x) (tape x)) enc encBits := by
  have n := sz.secret.comp hz
  have M := sz.members.comp hz
  have q := sz.queries.comp hz
  have Q := unary_add' q (.const 1)
  have size := unary_mul' n Q
  have w := binary_two_pow.comp (unary_add' (binary_clog_two.comp (unary_to_binary.comp Q)) size)
  have a := bitsToNat.comp ht
  have d := binary_mod' a w
  have high := binary_two_pow.comp size
  have pos := binary_div' d high
  have lo := binary_min_unary' Q pos
  have hi := binary_min_unary' Q (binary_add' pos (.const 1))
  have tail := Source.low_time.comp (size.prod (binary_mod' d high))
  have cap := unary_add' Q (.const 1)
  have width := unary_min.comp ((unary_min.comp (hk.prod cap)).prod cap)
  have cfg := pair_time (unaryWord_time M) (pair_time (unaryWord_time q) (unaryWord_time width))
  have raw := Source.low_time.comp ((sz.privateBits.comp hz).prod (binary_div' a w))
  exact pair_time raw (pair_time cfg
    (pair_time (unaryWord_time lo) (pair_time (unaryWord_time hi) (replies_time n Q tail))))

abbrev Tape (bits q r : Nat → Nat) (z : Nat) :=
  Fin (count (Extra.width r (Single.coins bits q)) z)

def first (t : Tape bits q r z) := (Extra.unpack r (Single.coins bits q) z t.val).1

def options (t : Tape bits q r z) :=
  (Phase.Meter.prepare (Single.program (q z)) (bits z)
    (Single.code bits q z (Extra.unpack r (Single.coins bits q) z t.val).2)).value

def config (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) :=
  control (m z) (q z) (Phase.cap (q z+1) (clipped q z k)) (options t).1 (options t).2

theorem value (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) :
    split bits m q r z k (toss t) = pair (toss (first t)) (config m k t) := by
  let j := Extra.unpack r (Single.coins bits q) z t.val
  let d := Single.code bits q z j.2
  have raw : (first t).val = t.val / 2^(Single.coins bits q z) := by
    unfold first Extra.unpack
    simp only [Nat.mod_eq_of_lt t.isLt]
    rfl
  have seed : d.val = t.val % 2^(Single.coins bits q z) := by
    unfold d j Extra.unpack
    simp only [Nat.mod_eq_of_lt t.isLt]
    rfl
  have id : ofBits (toss t) = t.val := by
    rw [toss, rank_word, Equiv.apply_symm_apply]
  have orig : BitString.lowBits (r z) (t.val / 2^(Single.coins bits q z)) = toss (first t) := by
    rw [← raw, word_rank]
    rfl
  simp only [split, id, config, options, Phase.Meter.prepare_value]
  rw [show Nat.clog 2 (q z+1) + bits z * (q z+1) = Single.coins bits q z from rfl,
    orig, ← seed]
  have rows := replies_value d
  unfold control
  rw [← rows, Nat.min_comm (q z+1) _, Nat.min_comm (q z+1) _]
  rfl

theorem first_short (t : Tape bits q r z) : (toss (first t)).length ≤ (toss t).length := by
  simp only [toss, List.length_ofFn, Extra.width]
  omega

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient
