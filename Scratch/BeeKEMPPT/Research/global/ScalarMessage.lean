import Scratch.BeeKEMPPT.Research.global.ScalarProduct
import Proofs.BeeKEM.PPT.Frontier.Engine
import Scratch.BeeKEMPPT.Research.lineage.ThinCPA
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {n b : ℕ}

def index : Addresses n → ℕ
  | none => 0
  | some i => i.val + 1

@[simp] theorem index_lt (i : Addresses n) : index i < n+1 := by
  cases i <;> simp [index]

@[simp] theorem index_fin (i : Fin (n+1)) : index (finSuccEquiv n i) = i.val := by
  cases i using Fin.cases <;> simp [index]

def part (b i : ℕ) (w : Word) : Word := (w.drop (i*b)).take b

@[fun_prop] theorem part_time {α : Type} {e : α ↪ Word} {b i : α → ℕ} {w : α → Word}
    (hb : ComputableInPolyTime b e encUnary)
    (hi : ComputableInPolyTime i e encUnary)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a => part (b a) (i a) (w a)) e encBits := by
  have off := unary_mul' hi hb
  have drop := (dropUnary (encA := encBool) (encL := encList encBool)).comp
    (((bits_encList_polyTime encBool).1.comp hw).prod off)
  exact take_time ((bits_encList_polyTime encBool).2.comp drop) hb

def position (i : Addresses n) (j : Fin b) : Fin (width n b) :=
  Fin.castAdd (n*b) (match i with
    | none => Fin.castAdd (n*b) j
    | some r => Fin.natAdd b (finProdFinEquiv (r, j)))

theorem position_val (i : Addresses n) (j : Fin b) :
    (position i j).val = index i * b + j.val := by
  cases i with
  | none => simp [position, index]
  | some r =>
    simp only [position, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val, index]
    rw [Nat.add_mul, one_mul, Nat.mul_comm b r.val]
    omega

theorem read_at (x : Bits (width n b)) (i : Addresses n) (j : Fin b) :
    getHead (blocks n b x).1 i j = x (position i j) := by
  cases i <;> rfl

theorem part_head (x : Bits (width n b)) (i : Addresses n) :
    part b (index i) (List.ofFn x) = List.ofFn (getHead (blocks n b x).1 i) := by
  have h := Nat.mul_le_mul_right b (index_lt i)
  rw [← headWidth_eq n b, Nat.succ_mul] at h
  unfold part
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left_iff]
    unfold width
    omega
  intro k hk hk'
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn, read_at]
  apply congrArg x
  apply Fin.ext
  rw [position_val]

section Family

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z))

theorem part_message (z : ℕ) (m : Private (R z) (copies z)) (i : Addresses (copies z)) :
    part (bits z) (index i) (message (setup S H) z m) = message S z (m i) := by
  change part (bits z) (index i) (List.ofFn (encode (S.e z) m)) = _
  rw [part_head]
  simp only [encode, Equiv.apply_symm_apply]
  cases i <;> rfl

theorem valid_part {z : ℕ} {w : Word} (hw : PPT.valid (setup S H) z w = true)
    (i : Addresses (copies z)) :
    PPT.valid S z (part (bits z) (index i) w) = true := by
  have eq := (beq_iff_eq.mp hw : message (setup S H) z (unpack (setup S H) z w) = w)
  rw [← eq, part_message, valid_message]

theorem unpack_part {z : ℕ} {w : Word} (hw : PPT.valid (setup S H) z w = true)
    (i : Addresses (copies z)) :
    unpack S z (part (bits z) (index i) w) = unpack (setup S H) z w i := by
  have eq := (beq_iff_eq.mp hw : message (setup S H) z (unpack (setup S H) z w) = w)
  conv_lhs => rw [← eq, part_message, unpack_message]

theorem valid_frame (z : ℕ) (w : Word) :
    PPT.valid (setup S H) z w = true ↔
      ∃ h : Head (copies z) (bits z),
        w = List.ofFn ((blocks (copies z) (bits z)).symm (h, fun _ _ => false)) ∧
        ∀ i, PPT.valid S z (List.ofFn (getHead h i)) = true := by
  constructor
  · intro hw
    let m := unpack (setup S H) z w
    refine ⟨headEquiv _ _ (S.e z ∘ m), (beq_iff_eq.mp hw).symm, fun i => ?_⟩
    cases i <;> exact valid_message S z _
  · rintro ⟨h,rfl,valid⟩
    let m : Private (R z) (copies z) := fun i => unpack S z (List.ofFn (getHead h i))
    have enc (i) : S.e z (m i) = getHead h i :=
      List.ofFn_injective (beq_iff_eq.mp (valid i))
    have eq : headEquiv _ _ (S.e z ∘ m) = h :=
      (headEquiv _ _).eq_symm_apply.mp (funext enc)
    rw [← eq]
    exact valid_message (setup S H) z m

end Family

namespace Slice

open Cslib.Probability

variable {σ : Type} {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z))

abbrev Saved (σ : Type) := ℕ × ThinCPA.Out σ
abbrev state (s : σ ↪ Word) := encProd encUnary (ThinCPA.words s)

def submit (b i : ℕ) (p : MessagePair Word) : MessagePair Word :=
  ⟨part b i p.msg₀, part b i p.msg₁⟩

theorem select (b i : ℕ) (p : MessagePair Word) (dir : Bool) :
    (submit b i p).select dir = part b i (p.select dir) := by cases dir <;> rfl

def adapt (b n : ℕ) (A : Stage σ) (last : Saved σ → Word → ProbComp Bool) :
    Stage (Saved σ) where
  choose w := do
    let p ← A.choose w
    let i ← ProbComp.sampleDyadicIndex n
    return (submit b i p.1, i, p)
  guess := last

def keep (z : ℕ) (out : ThinCPA.Out (Saved σ)) : Bool :=
  let i := out.2.1
  let p := out.2.2.1
  decide (i < copies z + 1) &&
    (PPT.valid (setup S H) z p.msg₀ && PPT.valid (setup S H) z p.msg₁) &&
    ((out.1.msg₀ == part (bits z) i p.msg₀) && (out.1.msg₁ == part (bits z) i p.msg₁))

theorem kept (z i : ℕ) (p : ThinCPA.Out σ) :
    keep S H z (submit (bits z) i p.1, i, p) =
      (decide (i < copies z + 1) &&
        (PPT.valid (setup S H) z p.1.msg₀ && PPT.valid (setup S H) z p.1.msg₁)) := by
  simp [keep, submit]

theorem legal (z : ℕ) (out : ThinCPA.Out (Saved σ)) (yes : keep S H z out = true) :
    (PPT.valid S z out.1.msg₀ && PPT.valid S z out.1.msg₁) = true := by
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at yes
  obtain ⟨⟨hi, h₀, h₁⟩, e₀, e₁⟩ := yes
  let j : Fin (copies z + 1) := ⟨out.2.1,hi⟩
  rw [e₀, e₁]
  simpa only [index_fin, j, Bool.and_eq_true] using
    And.intro (valid_part S H h₀ (finSuccEquiv _ j)) (valid_part S H h₁ (finSuccEquiv _ j))

variable {s : σ ↪ Word} {A : ℕ → Stage σ}
  {last : ℕ → Saved σ → Word → ProbComp Bool}

abbrev LastTime (s : σ ↪ Word) (last : ℕ → Saved σ → Word → ProbComp Bool) :=
  IsPPTOn (encProd encUnary (encProd (state s) encBits)) encBool
    (fun a => last a.1 a.2.1 a.2.2)

theorem time (hb : ComputableInPolyTime bits encUnary encUnary)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hA : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A)
    (hl : LastTime s last) :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool (state s)
      (fun z => adapt (bits z) (copies z) (A z) (last z)) := by
  constructor
  · have start := hA.choose
    unfold state ThinCPA.words
    realize_ppt [adapt, submit]
  · exact hl

def compared (z : ℕ) (enc : Word → ProbComp Word) (A : Stage σ)
    (last : Saved σ → Word → ProbComp Bool) (dir : Bool) : PMF Bool :=
  (A.choose []).eval.bind fun p =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin (dyadicSize (copies z)))).bind fun i =>
      if decide (i.val < copies z + 1) &&
        (PPT.valid (setup S H) z p.1.msg₀ && PPT.valid (setup S H) z p.1.msg₁)
      then (enc (part (bits z) i.val (p.1.select dir)) >>= last (i.val,p)).eval
      else PMF.pure false

theorem compared_eq (z : ℕ) (enc : Word → ProbComp Word) (A : Stage σ)
    (last : Saved σ → Word → ProbComp Bool) (dir : Bool) :
    compared S H z enc A last dir = ThinCPA.filtered (keep S H z) enc
      (adapt (bits z) (copies z) A last) dir := by
  simp only [ThinCPA.filtered, adapt, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_sampleDyadicIndex, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_apply, kept,
    ThinCPA.ref, select, compared]

variable {m q r : ℕ → ℕ} {W : Wire R}
  [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]
  [∀ z, MeasurableSpace (R z).DK] [∀ z, MeasurableSpace (R z).Coins]
  [∀ z, Countable (R z).Coins] [∀ z, MeasurableSingletonClass (R z).DK]
  [∀ z, MeasurableSingletonClass (R z).Coins]

theorem single (p : Inputs S W m q r) (se : SingleCPA S W)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hA : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A)
    (hl : LastTime s last) :
    Cslib.Crypto.Negligible fun z => Cslib.Crypto.Game.advantage
      (compared S H z (drawCipher S p.program z) (A z) (last z) true)
      (compared S H z (drawCipher S p.program z) (A z) (last z) false) := by
  simp_rw [compared_eq]
  exact ThinCPA.selected se (draw_cipher_time p.size.secret p.size.coins p.good.time)
    (fun z w h => (draw_cipher_law S p.program z w).trans (sample_cipher p.good.encrypt z w h))
    (time p.size.secret hn hA hl) (keep S H) (legal S H)

end Slice

end Proofs.BeeKEM.Security.ScalarTransfer.Product
