import Scratch.BeeKEMPPT.Research.global.ScalarPayload

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {R : ℕ → Suite} {bits copies D N L : ℕ → ℕ} {n b : ℕ}
    {S : Setup R bits} {W : Wire R} {H : ∀ z, Payload (R z) (copies z) (bits z)}
    {C : PPT.Local}

def replay (C : PPT.Local) (z n b : ℕ) (old focus ct : Word) : Word :=
  let key := C.share (z,focus,old)
  Fields.left ((key.drop (headWidth n b)).zipWith Bool.xor (Fields.right ct))

theorem replay_time {A : Type} {e : A ↪ Word} {z n b : A → ℕ} {x y w : A → Word}
    (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hx : ComputableInPolyTime x e encBits) (hy : ComputableInPolyTime y e encBits)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a => replay C (z a) (n a) (b a) (x a) (y a) (w a)) e encBits := by
  have k := ht.share.comp (hz.prod (hy.prod hx))
  have t := Machine.skip_time k (unary_add' hb (unary_mul' hn hb))
  exact Fields.left_time (bitsZipWithInput Bool.xor t (Fields.right_time hw))

theorem tail_drop (k : Block n b) :
    (List.ofFn ((blocks n b).symm k)).drop (headWidth n b) =
      List.ofFn ((vector n b).symm k.2) := by
  change (List.ofFn ((cut (headWidth n b) (n*b)).symm
    ((splitHead n b).symm k.1, (vector n b).symm k.2))).drop (headWidth n b) = _
  rw [KeyLaw.split_right, Equiv.apply_symm_apply]

theorem replay_value (ok : ShareCorrect (setup S H) (wire S H W) C) (z : ℕ)
    (s : Private (R z) (copies z)) (f : Public (R z) (copies z))
    (y : Cipher (R z) (copies z) (bits z)) :
    replay C z (copies z) (bits z) (message (setup S H) z s)
      ((wire S H W).pk z f) ((wire S H W).ct z y) =
    Fields.left (tailWord (copies z) (bits z) (shift (pack (table (S.key z) f s)).2 y.2)) := by
  unfold replay
  rw [ok]
  change Fields.left (((List.ofFn ((blocks (copies z) (bits z)).symm
    (pack (table (S.key z) f s)))).drop (headWidth (copies z) (bits z))).zipWith Bool.xor
      (Fields.right (Fields.pair (wordArray (copies z) (W.ct z) y.1)
        (tailWord (copies z) (bits z) y.2)))) = _
  rw [tail_drop, Fields.right_pair]
  exact congrArg Fields.left (Machine.tail_correct _ _)

theorem replay_honest (ok : ShareCorrect (setup S H) (wire S H W) C) (z : ℕ)
    (a f : Public (R z) (copies z)) (m : Private (R z) (copies z))
    (t : Addresses (copies z) → (R z).Coins) (u : Bits (H z).length) :
    let y := enclose (S.key z) (pack (table (S.key z) a ((S.K z).sk ∘ f)))
      m t ((H z).seed u) (H z).write
    replay C z (copies z) (bits z) (message (setup S H) z ((S.K z).sk ∘ a))
      ((wire S H W).pk z f) ((wire S H W).ct z y) =
    Fields.left (tailWord (copies z) (bits z) ((H z).write (row ((H z).seed u) (m none)))) := by
  dsimp only
  rw [replay_value ok, symmetric (S.K z) (S.key z) a f]
  simp only [enclose, twice]

theorem candidate (k : Block n b) :
    part b 0 (List.ofFn ((blocks n b).symm k)) = List.ofFn k.1.1 := by
  rw [show 0 = index (none : Addresses n) from rfl, part_head, Equiv.apply_symm_apply]
  rfl

theorem label {α : Type} (e : α ↪ Word) (x : Addresses n → α) :
    Fields.get (wordArray n e x) 0 = e (x none) :=
  Machine.array_read e x none

def present (C : PPT.Local) (z n b : ℕ) (old focus pk q ct key : Word) : Word × Word × Word × Word :=
  (Fields.get q 0,Fields.get pk 0,replay C z n b old focus ct,part b 0 key)

theorem present_time {A : Type} {e : A ↪ Word} {z n b : A → ℕ} {x f p q w u : A → Word}
    (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hx : ComputableInPolyTime x e encBits) (hf : ComputableInPolyTime f e encBits)
    (hp : ComputableInPolyTime p e encBits) (hq : ComputableInPolyTime q e encBits)
    (hw : ComputableInPolyTime w e encBits) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime
      (fun a => present C (z a) (n a) (b a) (x a) (f a) (p a) (q a) (w a) (u a))
      e (encProd encBits (encProd encBits (encProd encBits encBits))) :=
  (Fields.get_time hq (.const 0)).prod ((Fields.get_time hp (.const 0)).prod
    ((replay_time ht hz hn hb hx hf hw).prod (part_time hb (.const 0) hu)))

theorem present_value (ok : ShareCorrect (setup S H) (wire S H W) C) (z : ℕ)
    (s : Private (R z) (copies z)) (f p q : Public (R z) (copies z))
    (y : Cipher (R z) (copies z) (bits z)) (u : Block (copies z) (bits z)) :
    present C z (copies z) (bits z) (message (setup S H) z s)
      ((wire S H W).pk z f) ((wire S H W).pk z p) ((wire S H W).pk z q)
      ((wire S H W).ct z y) (List.ofFn ((setup S H).enc z u)) =
    (W.pk z (q none),W.pk z (p none),
      Fields.left (tailWord (copies z) (bits z) (shift (pack (table (S.key z) f s)).2 y.2)),
      List.ofFn u.1.1) := by
  unfold present
  rw [replay_value ok]
  exact Prod.ext (label _ q) (Prod.ext (label _ p) (Prod.ext rfl (candidate u)))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding
