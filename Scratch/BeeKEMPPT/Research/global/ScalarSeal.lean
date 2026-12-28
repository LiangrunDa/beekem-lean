import Scratch.BeeKEMPPT.Research.global.ScalarProgram

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open KeyLaw (split_left split_right xor_word)

variable {R : ℕ → Suite} {bits copies m q r : ℕ → ℕ}
    {S : Setup R bits} {H : ∀ z, Payload (R z) (copies z) (bits z)} {W : Wire R}
    {C : PPT.Local}

namespace Machine

variable {n b : ℕ}

def headers (C : PPT.Local) (z n b c : ℕ) (msg key coins : Word) : Word :=
  Fields.tab (n+1) (fun i => C.encrypt (((z,part b i msg),part b i key),
    part c i (coins.take (headWidth n c))))

def sealAll (S : Setup R bits) (copies : ℕ → ℕ) (C : PPT.Local)
    (payload : ℕ × Word × Word → Word) : Seal := fun a =>
  let z := a.1.1.1
  let n := copies z
  let b := bits z
  let c := (S.coins z).length
  let msg := a.1.1.2
  let key := a.1.2
  let coins := a.2
  let record := payload (z,part b 0 msg, coins.drop (headWidth n c))
  frame (headers C z n b c msg key coins, (key.drop (headWidth n b)).zipWith Bool.xor record)

theorem skip_time {A : Type} {e : A ↪ Word} {w : A → Word} {j : A → ℕ}
    (hw : ComputableInPolyTime w e encBits) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => (w a).drop (j a)) e encBits :=
  (bits_encList_polyTime encBool).2.comp ((dropUnary (encA := encBool) (encL := encList encBool)).comp
    (((bits_encList_polyTime encBool).1.comp hw).prod hj))

theorem sealAll_time (prog : Payload.Program S H) (size : Sizes S m q r)
    (ht : LocalTime C) (hn : ComputableInPolyTime copies encUnary encUnary) :
    SealTime (sealAll S copies C prog.encode) := by
  let word := encProd encUnary encBits
  let pre := encProd word encBits
  let e := encProd pre encBits
  have a := ComputableInPolyTime.fst pre encBits
  have z := a.fst'.fst'
  have msg := a.fst'.snd'
  have key := a.snd'
  have coins := ComputableInPolyTime.snd pre encBits
  have n := hn.comp z
  have b := size.secret.comp z
  have c := size.coins.comp z
  have lc := unary_add' c (unary_mul' n c)
  have lb := unary_add' b (unary_mul' n b)
  have record := prog.time.comp (z.prod ((part_time b (.const 0) msg).prod (skip_time coins lc)))
  have tail := bitsZipWithInput Bool.xor (skip_time key lb) record
  have x := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have text := part_time (b.comp x) i (msg.comp x)
  have secret := part_time (b.comp x) i (key.comp x)
  have random := part_time (c.comp x) i ((take_time coins lc).comp x)
  have ct := ht.encrypt.comp ((((z.comp x).prod text).prod secret).prod random)
  let f := fun (y : ((ℕ × Word) × Word) × Word) j => C.encrypt (((y.1.1.1,
    part (bits y.1.1.1) j y.1.1.2),part (bits y.1.1.1) j y.1.2),
    part (S.coins y.1.1.1).length j (y.2.take (headWidth (copies y.1.1.1) (S.coins y.1.1.1).length)))
  exact frame_time.comp ((Fields.tab_time (f := f) (unary_add' n (.const 1)) ct).prod tail)

theorem headers_correct (H : ∀ z, Payload (R z) (copies z) (bits z)) (ok : EncryptCorrect S W C)
    (z : ℕ) (x : Private (R z) (copies z)) (k : Bits (width (copies z) (bits z)))
    (t : Bits (tapeWidth (H z) (S.coins z).length)) :
    headers C z (copies z) (bits z) (S.coins z).length
      (message (setup S H) z x) (List.ofFn k) (List.ofFn t) =
    wordArray (copies z) (W.ct z)
      (((family S H z).enc (blocks (copies z) (bits z) k) x t).1) := by
  unfold headers
  apply array_write
  intro i
  rw [part_message, part_head, split_left, part_tape]
  exact ok z _ _ _

theorem tail_correct (x y : Tail n b) :
    (List.ofFn ((vector n b).symm x)).zipWith Bool.xor (List.ofFn ((vector n b).symm y)) =
    tailWord n b (shift x y) := by
  rw [xor_word]
  rfl

theorem sealAll_correct (prog : Payload.Program S H) (ok : EncryptCorrect S W C)
    (z : ℕ) (x : Private (R z) (copies z)) (k : Bits (width (copies z) (bits z)))
    (t : Bits (tapeWidth (H z) (S.coins z).length)) :
    sealAll S copies C prog.encode (((z,message (setup S H) z x),List.ofFn k),List.ofFn t) =
      (wire S H W).ct z ((family S H z).enc (blocks (copies z) (bits z) k) x t) := by
  let y := (family S H z).enc (blocks (copies z) (bits z) k) x t
  change _ = frame (wordArray (copies z) (W.ct z) y.1,tailWord (copies z) (bits z) y.2)
  unfold sealAll
  apply congrArg frame
  refine Prod.ext (headers_correct H ok z x k t) ?_
  dsimp only
  rw [show 0 = index (none : Addresses (copies z)) from rfl, part_message,
    split_right, split_right, prog.correct]
  let r := (H z).write (row ((H z).seed (coinTapes (H z) (S.coins z).length t).2) (x none))
  have eq : (cut (headWidth (copies z) (bits z)) (copies z * bits z) k).2 =
      (vector (copies z) (bits z)).symm (blocks (copies z) (bits z) k).2 :=
    ((vector (copies z) (bits z)).symm_apply_apply _).symm
  rw [eq]
  exact tail_correct (blocks (copies z) (bits z) k).2 r

end Machine
end Proofs.BeeKEM.Security.ScalarTransfer.Product
