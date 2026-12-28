module

public import CslibFrontier.Crypto.Negligible.Basic
public import Proofs.BeeKEM.PPT.Frontier.Layout
public import Proofs.BeeKEM.PPT.Frontier.Accept
public import CslibFrontier.Probability.PMF.RealExpect
public import CslibFrontier.Tactic.RealizePPT
public import Proofs.BeeKEM.PPT.Scalar.Product
public import Proofs.BeeKEM.PPT.Frontier.Engine
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Probability.PMF.Uniform

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.ThinCPA

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped NNReal

variable {σ : Type}
abbrev Out (σ : Type) := MessagePair Word × σ
abbrev words (s : σ ↪ Word) := encProd (encMessagePair encBits) s

def ref (enc : Word → ProbComp Word) (A : Stage σ) (x : Out σ) (b : Bool) : ProbComp Bool := do
  let c ← enc (x.1.select b)
  A.guess x.2 c

noncomputable def amplify (enc : Word → ProbComp Word) (A : Stage σ) : Stage (Out σ) where
  choose t := do
    let x ← A.choose t
    return (x.1,x)
  guess x c := calibratedTest (ref enc A x true) (ref enc A x false) (A.guess x.2 c)

variable {enc : Nat → Word → ProbComp Word} {A : Nat → Stage σ} {s : σ ↪ Word}
theorem time (he : IsPPT encBits enc)
    (ha : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A) :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool (words s)
      (fun z ↦ amplify (enc z) (A z)) := by
  have first := ha.choose
  have last := ha.guess
  have sampler := he.on
  constructor
  · unfold words
    realize_ppt [amplify]
  · simp only [words, amplify, ref, MessagePair.select_true, MessagePair.select_false]
    realize_ppt

noncomputable def gap (g h : PMF Bool) : ℝ := (g true).toReal - (h true).toReal

private theorem bounded (g h : PMF Bool) : |gap g h| ≤ 1 := by
  simpa only [gap, Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, NNReal.coe_one]
    using NNReal.coe_le_coe.mpr (Crypto.Game.advantage_le_one g h)

private theorem avg {α : Type} (μ : PMF α) (g h : α → PMF Bool) :
    gap (μ.bind g) (μ.bind h) = ∑' x, (μ x).toReal * gap (g x) (h x) := by
  have hs (k : α → PMF Bool) : Summable fun x ↦ (μ x).toReal * (k x true).toReal :=
    Cslib.Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun x _ ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact Cslib.Probability.PMF.toReal_apply_le_one _ _
  simp only [gap, Cslib.Probability.PMF.bind_apply_toReal_tsum, ← (hs g).tsum_sub (hs h), mul_sub]

theorem mixture {α : Type} (μ : PMF α) (f g h j : α → PMF Bool)
    (pt : ∀ x, gap (f x) (g x) ^ 2 ≤ gap (h x) (j x)) :
    Crypto.Game.advantage (μ.bind f) (μ.bind g) ^ 2 ≤
      Crypto.Game.advantage (μ.bind h) (μ.bind j) := by
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_pow, Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, sq_abs]
  change gap _ _ ^ 2 ≤ |gap _ _|
  apply le_trans _ (le_abs_self _)
  rw [avg, avg]
  refine le_trans (Cslib.Probability.PMF.sq_tsum_toReal_mul_le μ (C := 1)
    (fun x _ ↦ bounded (f x) (g x))) ?_
  refine Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (pt x)
    ENNReal.toReal_nonneg) ?_ ?_
  · refine Cslib.Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) ?_
    intro x _
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (bounded _ _)
  · exact Cslib.Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1)
      (fun _ _ ↦ bounded _ _)

noncomputable def filtered (keep : Out σ → Bool) (enc : Word → ProbComp Word)
    (A : Stage σ) (b : Bool) : PMF Bool :=
  (ProbComp.eval (A.choose [])).bind fun x ↦
    if keep x then ProbComp.eval (ref enc A x b) else PMF.pure false

section Fixed
variable (ok : Word → Bool) (send : Word → PMF Word) (localEnc : Word → ProbComp Word)
    (law : ∀ w, ok w = true → ProbComp.eval (localEnc w) = send w)
    (T : Stage σ)

include law
theorem oriented (b : Bool) :
    play ok send (amplify localEnc T) b = (ProbComp.eval (T.choose [])).bind fun x ↦
      if ok x.1.msg₀ && ok x.1.msg₁ then
        ProbComp.eval (calibratedTest (ref localEnc T x true) (ref localEnc T x false)
          (ref localEnc T x b))
      else PMF.pure false := by
  simp only [play, amplify, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  apply congrArg (PMF.bind _)
  funext x
  split
  · rename_i good
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp good
    have e := law (x.1.select b) (by cases b; exact u; exact v)
    rw [← e]
    simp only [calibratedTest, ProbComp.eval_bind, ProbComp.eval_map, ref, PMF.map_bind]
    rw [PMF.bind_comm]
  · rfl

theorem filtered_sq (keep : Out σ → Bool)
    (sub : ∀ x, keep x = true → (ok x.1.msg₀ && ok x.1.msg₁) = true) :
    Crypto.Game.advantage (filtered keep localEnc T true) (filtered keep localEnc T false) ^ 2 ≤
      Crypto.Game.advantage (play ok send (amplify localEnc T) true)
        (play ok send (amplify localEnc T) false) := by
  rw [oriented ok send localEnc law T, oriented ok send localEnc law T]
  apply mixture
  intro x
  by_cases legal : (ok x.1.msg₀ && ok x.1.msg₁) = true
  · simp only [legal, ite_true, gap]
    have eq := calibratedTest_gap (ref localEnc T x true) (ref localEnc T x false)
    simp only [Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability, sq_abs] at eq
    split
    · exact eq.symm.le
    · simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact eq.symm ▸ sq_nonneg _
  · have no : keep x ≠ true := mt (sub x) legal
    simp [no, legal, gap]

theorem filtered_eq (b : Bool) :
    play ok send T b = filtered (fun x ↦ ok x.1.msg₀ && ok x.1.msg₁) localEnc T b := by
  unfold filtered play
  apply congrArg (PMF.bind _)
  funext x
  split
  · rename_i good
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp good
    rw [← law (x.1.select b) (by cases b; exact u; exact v)]
    simp only [ref, ProbComp.eval_bind]
  · rfl

end Fixed

variable {ok ok' : Nat → Word → Bool} {send send' : Nat → Word → PMF Word}
theorem selected (safe : CPA ok send) (he : IsPPT encBits enc)
    (law : ∀ z w, ok z w = true → ProbComp.eval (enc z w) = send z w)
    (ha : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A)
    (keep : Nat → Out σ → Bool)
    (sub : ∀ z x, keep z x = true → (ok z x.1.msg₀ && ok z x.1.msg₁) = true) :
    Cslib.Crypto.Negligible fun z ↦ Crypto.Game.advantage
      (filtered (keep z) (enc z) (A z) true) (filtered (keep z) (enc z) (A z) false) := by
  have small := safe _ _ _ (time he ha)
  exact Cslib.Crypto.negligible_of_le small.sqrt fun z ↦ NNReal.le_sqrt_iff_sq_le.mpr
    (filtered_sq _ _ _ (law z) _ _ (sub z))

theorem shrink (safe : CPA ok send) (he : IsPPT encBits enc)
    (law : ∀ z w, ok z w = true → ProbComp.eval (enc z w) = send z w)
    (sub : ∀ z w, ok' z w = true → ok z w = true ∧ send' z w = send z w) :
    CPA ok' send' := by
  intro τ state B hb
  let gate (z : Nat) (x : Out τ) := ok' z x.1.msg₀ && ok' z x.1.msg₁
  have le (z : Nat) (x : Out τ) (h : gate z x = true) :
      (ok z x.1.msg₀ && ok z x.1.msg₁) = true := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨(sub z _ a).1,(sub z _ b).1⟩
  have law' (z : Nat) (w : Word) (h : ok' z w = true) :
      ProbComp.eval (enc z w) = send' z w :=
    (law z w (sub z w h).1).trans (sub z w h).2.symm
  simp only [filtered_eq _ _ _ (law' _) _ _]
  exact selected safe he law hb gate le

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem single (p : Inputs S W m q r) (se : SingleCPA S W)
    (sub : ∀ z w, ok' z w = true → valid S z w = true ∧ send' z w = PPT.encrypt S W.ciphertext z w) :
    CPA ok' send' :=
  shrink se (draw_cipher_time p.size.secret p.size.coins p.good.time)
    (fun z w h ↦ (draw_cipher_law S p.program z w).trans (sample_cipher p.good.encrypt z w h)) sub

end Proofs.BeeKEM.Security.PPT.Frontier.ThinCPA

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

end

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (finite finite_prod)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv
  uniformOfFintype_prod_map_fst)

variable {P : Suite} {n b c : ℕ}

abbrev Bundle (n b c : ℕ) :=
  (Addresses n → Bits b) × (Addresses n → Bits c) × Tail n b

def record (H : Payload P n b) (m : Private P n) (v : Bits H.length) :=
  H.write (row (H.seed v) (m none))

def balance (H : Payload P n b) (m : Private P n) (c : ℕ) :
    Block n b × Bits (tapeWidth H c) ≃ Bundle n b c × Bits H.length where
  toFun y :=
    let t := coinTapes H c y.2
    ((getHead y.1.1, t.1, shift (record H m t.2) y.1.2), t.2)
  invFun x :=
    ((headEquiv n b x.1.1, shift (record H m x.2) x.1.2.2),
      (coinTapes H c).symm (x.1.2.1, x.2))
  left_inv y := by
    simp only [twice, Prod.mk.eta, Equiv.symm_apply_apply]
    rfl
  right_inv x := by
    simp only [Equiv.apply_symm_apply, twice]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact (headEquiv n b).left_inv _

def envelope (key : P.DK ≃ Bits b) (coins : Bits c → P.Coins)
    (m : Private P n) (v : Bundle n b c) : Cipher P n b :=
  ((fun i => P.enc (key.symm (v.1 i)) (m i) (coins (v.2.1 i))), v.2.2)

theorem balance_enc (H : Payload P n b) (m : Private P n) (key : P.DK ≃ Bits b)
    (coins : Bits c → P.Coins) (x : Block n b × Bits (tapeWidth H c)) :
    (suite key coins H).enc x.1 m x.2 =
      envelope key coins m (balance H m c x).1 := by
  exact Prod.ext rfl (funext fun _ => add_comm _ _)

section Family

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z)) (W : Wire R)

abbrev RowTape (z : ℕ) := Bundle (copies z) (bits z) (S.coins z).length

def encWord (z : ℕ) (m : Private (R z) (copies z)) (v : RowTape (copies := copies) S z) : Word :=
  (wire S H W).ct z (envelope (S.key z) (fun u => ((S.coins z).run u).value) m v)

variable [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]

theorem tape_pmf (z : ℕ) :
    let d := (setup S H).S z
    letI := d.keys_prob
    letI := d.coins_prob
    (d.keys.prod d.coins).toPMF =
      uniformOfFintype (Block (copies z) (bits z) × Bits (tapeWidth (H z) (S.coins z).length)) := by
  dsimp only
  ext x
  rw [MeasureTheory.Measure.toPMF_apply, keys_law]
  have raw : ((setup S H).S z).coins = uniform (tapeWidth (H z) (S.coins z).length) :=
    MeasureTheory.Measure.map_id
  rw [raw]
  unfold uniform
  rw [show MeasureTheory.Measure.uniformOfFinset Finset.univ =
    finite (Bits (tapeWidth (H z) (S.coins z).length)) from rfl, finite_prod]
  simp [finite, Cslib.Probability.PMF.uniformOfFintype_apply]

theorem encrypt_law (z : ℕ) (w : Word) :
    PPT.encrypt (setup S H) (wire S H W).ciphertext z w =
      (uniformOfFintype (RowTape (copies := copies) S z)).map
        (encWord S H W z (unpack (setup S H) z w)) := by
  let m := unpack (setup S H) z w
  let eq := balance (H z) m (S.coins z).length
  simp only [PPT.encrypt]
  have hp := tape_pmf S H z
  dsimp only at hp
  rw [hp]
  conv_rhs =>
    rw [← uniformOfFintype_prod_map_fst (β := Bits (H z).length),
      ← uniformOfFintype_map_equiv eq, PMF.map_comp, PMF.map_comp]
  congr 1
  funext x
  exact congrArg ((wire S H W).ct z)
    (balance_enc (H z) m (S.key z) (fun u => ((S.coins z).run u).value) x)

end Family

end Proofs.BeeKEM.Security.ScalarTransfer.Product

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def cell (C : PPT.Local) (z b c i : ℕ) (p : MessagePair Word)
    (ct keys coins : Word) (j : ℕ) : Word :=
  if j = i then ct else
  let m := if i ≤ j then p.msg₀ else p.msg₁
  C.encrypt (((z,part b j m),part b j keys),part c j coins)

def response (C : PPT.Local) (z n b c i : ℕ) (p : MessagePair Word)
    (ct keys coins tail : Word) : Word :=
  frame (encList encBits ((List.range (n+1)).map (cell C z b c i p ct keys coins)), tail)

variable {C : PPT.Local}

@[fun_prop] theorem response_time (time : ComputableInPolyTime C.encrypt
    (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits) {α : Type} {e : α ↪ Word}
    {z n b c i : α → ℕ} {p : α → MessagePair Word} {ct keys coins tail : α → Word}
    (hz : ComputableInPolyTime z e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hp : ComputableInPolyTime p e (encMessagePair encBits))
    (ht : ComputableInPolyTime ct e encBits) (hk : ComputableInPolyTime keys e encBits)
    (hr : ComputableInPolyTime coins e encBits) (hd : ComputableInPolyTime tail e encBits) :
    ComputableInPolyTime
      (fun a => response C (z a) (n a) (b a) (c a) (i a) (p a) (ct a) (keys a) (coins a) (tail a))
      e encBits := by
  have base := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have slot := hi.comp base
  have eq := j.decide_eq' slot
  have le := binary_le' (unary_to_binary.comp slot) (unary_to_binary.comp j)
  have m := le.ite_decide ((encMessagePair_msg₀_polyTime hp).comp base)
    ((encMessagePair_msg₁_polyTime hp).comp base)
  have msg := part_time (hb.comp base) j m
  have key := part_time (hb.comp base) j (hk.comp base)
  have coin := part_time (hc.comp base) j (hr.comp base)
  have fresh := time.comp ((((hz.comp base).prod msg).prod key).prod coin)
  have one := eq.ite_decide (ht.comp base) fresh
  have all := mapWith one id' (unary_range' (unary_add' hn (.const 1)))
  have words : ComputableInPolyTime
      (fun a => encList encBits ((List.range (n a+1)).map
        (cell C (z a) (b a) (c a) (i a) (p a) (ct a) (keys a) (coins a)))) e encBits :=
    all.of_enc_eq fun _ => rfl
  exact frame_time.comp (words.prod hd)

variable {σ : Type} {R : ℕ → Suite} {bits copies m q r : ℕ → ℕ}
    {S : Setup R bits} {W : Wire R} {s : σ ↪ Word} {A : ℕ → Stage σ}

def finish (S : Setup R bits) (copies : ℕ → ℕ) (C : PPT.Local) (A : ℕ → Stage σ)
    (z : ℕ) (st : Saved σ) (ct : Word) : ProbComp Bool := do
  let k ← BitString.sampleList (headWidth (copies z) (bits z))
  let t ← BitString.sampleList (headWidth (copies z) (S.coins z).length)
  let u ← BitString.sampleList (copies z * bits z)
  (A z).guess st.2.2 (response C z (copies z) (bits z) (S.coins z).length st.1 st.2.1 ct k t u)

theorem finish_time (p : Inputs S W m q r)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hA : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A) :
    LastTime s (finish S copies p.program A) := by
  have hb := p.size.secret
  have hc := p.size.coins
  have last := hA.guess
  have ht := p.good.time.encrypt
  unfold LastTime state ThinCPA.words
  realize_ppt [finish, headWidth]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret

variable {n b : ℕ}

def shortPos (i : Addresses n) (j : Fin b) : Fin (headWidth n b) :=
  match i with
  | none => Fin.castAdd (n*b) j
  | some r => Fin.natAdd b (finProdFinEquiv (r, j))

theorem shortPos_val (i : Addresses n) (j : Fin b) :
    (shortPos i j).val = index i * b + j.val := by
  have h := position_val i j
  cases i <;> exact h

theorem tapes_get (x : Bits (headWidth n b)) (i : Addresses n) (j : Fin b) :
    tapes n b x i j = x (shortPos i j) := by
  cases i <;> rfl

theorem part_tape (x : Bits (headWidth n b)) (i : Addresses n) :
    part b (index i) (List.ofFn x) = List.ofFn (tapes n b x i) := by
  have h := Nat.mul_le_mul_right b (index_lt i)
  rw [← headWidth_eq n b, Nat.succ_mul] at h
  unfold part
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left_iff]
    omega
  intro k hk hk'
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn, tapes_get]
  apply congrArg x
  apply Fin.ext
  rw [shortPos_val]

end Proofs.BeeKEM.Security.ScalarTransfer.Product

end
