import Scratch.BeeKEMPPT.Research.global.ScalarInputs

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open KeyLaw (fixed fixed_time readBits readBits_ofFn)

variable {R : ℕ → Suite} {bits copies D N L : ℕ → ℕ}
    {S : Setup R bits} {n b : ℕ}

def fill (width : ℕ) (w : Word) :=
  Fields.pair w (List.replicate (width - (2*w.length+1)) false)

def put (n b : ℕ) (w : Word) : Tail n b :=
  vector n b (readBits (n*b) (fill (n*b) w))

theorem fixed_eq {w : Word} {m : ℕ} (h : w.length = m) : fixed m w = w := by
  subst m
  have eq : List.ofFn w.get = w := List.ofFn_get w
  unfold fixed
  rw [show readBits w.length w = w.get from by
    conv_lhs => arg 2; rw [← eq]
    exact readBits_ofFn _]
  exact eq

theorem read (w : Word) (hb : 0 < b) (room : 2*w.length+1 ≤ n) :
    Fields.left (tailWord n b (put n b w)) = w := by
  have fits := room.trans (Nat.le_mul_of_pos_right n hb)
  have size : (fill (n*b) w).length = n*b := by
    simp only [fill, Fields.pair, frame, length_encProd, encBits_apply, List.length_replicate]
    omega
  change Fields.left (List.ofFn ((vector n b).symm (vector n b _))) = _
  rw [Equiv.symm_apply_apply]
  change Fields.left (fixed (n*b) (fill (n*b) w)) = _
  rw [fixed_eq size, fill, Fields.left_pair]

theorem empty (w : Word) (n : ℕ) : tailWord n 0 (put n 0 w) = [] := by
  change List.ofFn ((vector n 0).symm (put n 0 w)) = _
  apply List.eq_nil_of_length_eq_zero
  simp

theorem put_time {A : Type} {e : A ↪ Word} {w : A → Word} {n b : A → ℕ}
    (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a => tailWord (n a) (b a) (put (n a) (b a) (w a))) e encBits := by
  have width := unary_mul' hn hb
  have first := unary_add' (unary_mul' (.const 2) (length_bits_comp hw)) (.const 1)
  have pad := (bitsReplicate false).comp (unary_sub' width first)
  have framed := Fields.pair_time hw pad
  refine (fixed_time width framed).of_enc_eq fun a => ?_
  change encBits (List.ofFn ((vector (n a) (b a)).symm (vector (n a) (b a) _))) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {write : ∀ z, Packet (R z) (D z) (N z) → Word}
    {seed : ∀ z, Bits (L z) → Seed (R z) (D z) (N z)}
    {run : ℕ × Word × Word → Word}

theorem space (hb : ComputableInPolyTime bits encUnary encUnary)
    (hl : ComputableInPolyTime L encUnary encUnary)
    (time : ComputableInPolyTime run (encProd encUnary (encProd encBits encBits)) encBits) :
    ∃ n, ComputableInPolyTime n encUnary encUnary ∧
      ∀ z (x : Bits (bits z)) (t : Bits (L z)),
        2*(run (z,List.ofFn x,List.ofFn t)).length+1 ≤ n z := by
  obtain ⟨c,d,h⟩ := time.polyBounded_length.exists_le
  let n := fun z => 2 * (c * (2*z+1+(2*bits z+1+L z)+1)^d) + 1
  refine ⟨n,?_,?_⟩
  · unfold n
    fun_prop
  intro z x t
  have e := h (z,List.ofFn x,List.ofFn t)
  simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
    List.length_ofFn] at e
  exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 e)

def make (bits copies : ℕ → ℕ)
    (seed : ∀ z, Bits (L z) → Seed (R z) (D z) (N z))
    (write : ∀ z, Packet (R z) (D z) (N z) → Word) (z : ℕ) :
    Payload (R z) (copies z) (bits z) where
  D := D z
  N := N z
  length := L z
  seed := seed z
  write := fun packet => put (copies z) (bits z) (write z packet)

variable (hb : ComputableInPolyTime bits encUnary encUnary)
    (hl : ComputableInPolyTime L encUnary encUnary)
    (time : ComputableInPolyTime run (encProd encUnary (encProd encBits encBits)) encBits)
    (ok : ∀ z x (t : Bits (L z)), run (z,message S z x,List.ofFn t) =
      write z (row (seed z t) x))

include hb hl time ok in
theorem choose :
    ∃ n : ℕ → ℕ, ComputableInPolyTime n encUnary encUnary ∧
      ∀ z x (t : Bits (L z)), 2*(write z (row (seed z t) x)).length+1 ≤ n z := by
  obtain ⟨n,hn,room⟩ := space hb hl time
  refine ⟨n,hn,fun z x t => ?_⟩
  rw [← ok z x t]
  exact room z (S.e z x) t

def program (hn : ComputableInPolyTime copies encUnary encUnary) :
    Payload.Program S (make bits copies seed write) where
  length := hl
  encode a := tailWord (copies a.1) (bits a.1) (put (copies a.1) (bits a.1) (run a))
  time := put_time (hn.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits)))
    (hb.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))) time
  correct z x t := congrArg (fun w => tailWord (copies z) (bits z)
    (put (copies z) (bits z) w)) (ok z x t)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding
