module

public import Proofs.BeeKEM.PPT.Frontier.Codec

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Source

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.Meter (Fair)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

theorem low_time : ComputableInPolyTime (fun p ↦ BitString.lowBits p.1 p.2)
    (encProd encUnary encNat) encBits :=
  (bits_encList_polyTime encBool).2.comp
    (mapWith (binary_testBit_binary (fst encNat encNat) (snd encNat encNat))
      (snd encUnary encNat) (range_binary' (fst encUnary encNat)))

theorem low_at {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    ComputableInPolyTime (fun p ↦ BitString.lowBits (n p.1) p.2) (encProd encUnary encNat) encBits :=
  low_time.comp ((hn.comp (fst encUnary encNat)).prod (snd encUnary encNat))

def bits {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    Source (fun z ↦ Oracle.RandomBits.bitsOf (n z)) where
  code _ x := List.ofFn x
  size := binary_two_pow.comp hn
  read p := BitString.lowBits (n p.1) p.2
  time := low_at hn
  value z i := by
    change BitString.lowBits (n z) i.val = List.ofFn ((Fair.identity (n z)).generator.get i)
    erw [Fair.value]
    exact word_rank (w := n z) i

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {C : Local}

theorem pair_value (ok : PairCorrect S W C) (z : ℕ) (i : Fin (S.T.pairs z).width) :
    C.pair (z, BitString.lowBits (S.pairs z).length i.val) =
      (W.pk z ((S.T.pairs z).get i).1, message S z ((S.T.pairs z).get i).2) := by
  change C.pair (z, BitString.lowBits (S.pairs z).length i.val) =
    (W.pk z ((S.pairs z).generator.get i).1, message S z ((S.pairs z).generator.get i).2)
  erw [Fair.value, word_rank (w := (S.pairs z).length) i]
  exact ok z _

def pairs (h : Sizes S m q r) (time : LocalTime C) (ok : PairCorrect S W C) :
    Source S.T.pairs where
  code z x := frame (W.pk z x.1, message S z x.2)
  size := binary_two_pow.comp h.pairs
  read p := frame (C.pair (p.1, BitString.lowBits (S.pairs p.1).length p.2))
  time := (time.pair.comp ((fst encUnary encNat).prod (low_at h.pairs))).of_enc_eq fun _ ↦ rfl
  value z i := congrArg frame (pair_value ok z i)

def publicKeys (h : Sizes S m q r) (time : LocalTime C) (ok : PairCorrect S W C) :
    Source (fun z ↦ (S.T.pairs z).first) where
  code z x := W.pk z x
  size := binary_two_pow.comp h.pairs
  read p := (C.pair (p.1, BitString.lowBits (S.pairs p.1).length p.2)).1
  time := (time.pair.comp ((fst encUnary encNat).prod (low_at h.pairs))).fst'
  value z i := congrArg Prod.fst (pair_value ok z i)

def keys (h : Sizes S m q r) : Source S.T.keys where
  code z x := List.ofFn (S.enc z x)
  size := binary_two_pow.comp h.secret
  read p := BitString.lowBits (bits p.1) p.2
  time := low_at h.secret
  value z i := by
    change BitString.lowBits (bits z) i.val = List.ofFn (S.enc z ((S.keys z).generator.get i))
    erw [Fair.value, word_rank (w := bits z) i]
    exact congrArg List.ofFn ((S.key z).apply_symm_apply _).symm

def coins (h : Sizes S m q r) (codec : CoinCodec S) : Source S.T.coins where
  code z x := codec.code z x
  size := binary_two_pow.comp h.coins
  read p := codec.write (p.1, BitString.lowBits (S.coins p.1).length p.2)
  time := codec.time.comp ((fst encUnary encNat).prod (low_at h.coins))
  value z i := by
    change codec.write (z, BitString.lowBits (S.coins z).length i.val) =
      codec.code z ((S.coins z).generator.get i)
    erw [Fair.value, word_rank (w := (S.coins z).length) i]
    exact codec.value z _

end Proofs.BeeKEM.Security.PPT.Frontier.Source
