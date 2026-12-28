import Scratch.BeeKEMPPT.Research.matrix.KeySlotTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)

def unpackTape (d a : ℕ) (t : Word) : ℕ × Word × Word × Word :=
  let k := ofBits (t.take d)
  let rest := t.drop d
  let tables := rest.take (a+a)
  (k, tables.take a, tables.drop a, rest.drop (a+a))

theorem unpackTape_value (n l b : ℕ) (x : Bits (total n l b)) :
    unpackTape (Nat.clog 2 (2*n+1)) (localWidth n l) (List.ofFn x) =
      let p := unroll n l b x
      ((rank _ p.1).val, List.ofFn p.2.1.1, List.ofFn p.2.1.2, List.ofFn p.2.2) := by
  dsimp only [unpackTape]
  rw [split_left, split_right, split_left, split_right, split_left, split_right, rank_word]
  rfl

def convertWords (C : Local) (z n l b : ℕ) (w t : Word) :=
  let p := unpackTape (Nat.clog 2 (2*n+1)) (localWidth n l) (fixed (total n l b) t)
  if p.1 < 2*n+1 then slotWords C z n l b p.1 w p.2.1 p.2.2.1 p.2.2.2 else []

theorem convertWords_value (C : Local) (n l b : ℕ → ℕ) (x : (ℕ × Word) × Word) :
    convertWords C x.1.1 (n x.1.1) (l x.1.1) (b x.1.1) x.1.2 x.2 = encode C n l b x := by
  unfold convertWords fixed
  rw [unpackTape_value]
  dsimp only [encode]
  split
  · rename_i h
    let y := unroll (n x.1.1) (l x.1.1) (b x.1.1) (readBits _ x.2)
    exact slotWords_value C x.1.1 x.1.2 ⟨(rank _ y.1).val,h⟩ y.2
  · rfl

theorem unpackTape_time {A : Type} {e : A ↪ Word} {d a : A → ℕ} {t : A → Word}
    (hd : ComputableInPolyTime d e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (ht : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun x ↦ unpackTape (d x) (a x) (t x)) e
      (encProd encNat (encProd encBits (encProd encBits encBits))) := by
  have number := bitsToNat.comp (take_time ht hd)
  have rest := bitsDropWithInput ht hd
  have tables := take_time rest (unary_add' ha ha)
  exact number.prod ((take_time tables ha).prod ((bitsDropWithInput tables ha).prod
    (bitsDropWithInput rest (unary_add' ha ha))))

theorem convertWords_time {A : Type} {e : A ↪ Word} {z n l b : A → ℕ}
    {w t : A → Word} {C : Local} (htime : LocalTime C)
    (hz : ComputableInPolyTime z e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hw : ComputableInPolyTime w e encBits) (ht : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun x ↦ convertWords C (z x) (n x) (l x) (b x) (w x) (t x))
      e encBits := by
  have count := unary_add' (unary_mul' (.const 2) hn) (.const 1)
  have d := (unary_clog_const 2).comp count
  have a := unary_add' hl (unary_mul' hn hl)
  have extra := unary_mul' hn hb
  have block := unary_add' (unary_add' hb extra) extra
  have size := unary_add' d (unary_add' (unary_add' a a) block)
  have p := unpackTape_time d a (fixed_time size ht)
  have flag := binary_lt' p.fst' (unary_to_binary.comp count)
  exact flag.ite_decide (slotWords_time htime hz hn hl hb p.fst' hw p.snd'.fst'
    p.snd'.snd'.fst' p.snd'.snd'.snd') (.const [])

theorem encode_time {C : Local} {n l b : ℕ → ℕ} (ht : LocalTime C)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (encode C n l b) (encProd (encProd encUnary encBits) encBits) encBits := by
  have x := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have t := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have go := convertWords_time ht x.fst' (hn.comp x.fst') (hl.comp x.fst') (hb.comp x.fst') x.snd' t
  exact go.of_enc_eq fun r ↦ congrArg encBits (convertWords_value C n l b r).symm

variable {P : ℕ → Suite} {bits copies : ℕ → ℕ} {S : Setup P bits} {W : PPT.Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] [∀ z, MeasurableSingletonClass (P z).DK]

theorem product_hkr {m q r : ℕ → ℕ} (H : ∀ z, Product.Payload (P z) (copies z) (bits z))
    (p : Inputs S W m q r) (hc : ComputableInPolyTime copies encUnary encUnary)
    (secure : HKR S W) :
    HKR (Product.setup S H) (Product.wire S H W) :=
  hkr H p hc secure (encode_time p.good.time hc p.size.pairs p.size.secret)

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw
