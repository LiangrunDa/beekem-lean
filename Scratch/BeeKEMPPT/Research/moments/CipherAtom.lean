import Scratch.BeeKEMPPT.ConditionalHKR
import Scratch.BeeKEMPPT.Research.fresh_joint.Rectangle

noncomputable section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.CipherAtom

open IdealSecret Cslib Cslib.Probability Turing.MultiTapeTM Finset MeasureTheory
open Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open JointRows.Bee (gen)
open JointRows.Bee.Rect (eval_tape expect_pair)
open scoped BigOperators NNReal ENNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

abbrev Msg (S : Setup P bits) (z : ℕ) := Bits (S.pairs z).length
abbrev Coin (S : Setup P bits) (z : ℕ) := Bits (S.coins z).length

def secret (S : Setup P bits) (z : ℕ) (x : Msg S z) := ((S.pairs z).run x).value.2

def shared (S : Setup P bits) (z : ℕ) (a f : Msg S z) : Bits (bits z) :=
  S.key z ((P z).share ((S.pairs z).run f).value.1 (secret S z a))

def box (S : Setup P bits) (W : Wire P) (z : ℕ) (k : Bits (bits z)) (t : Coin S z)
    (s : (P z).SK) : Word :=
  W.ct z ((P z).enc ((S.key z).symm k) s ((S.coins z).run t).value)

def eqWord (u v : Word) : ℝ := if u = v then 1 else 0

def collision (S : Setup P bits) (W : Wire P) (z : ℕ) (k : Bits (bits z)) : ℝ :=
  𝔼 t, 𝔼 x, 𝔼 y,
    eqWord (box S W z k t (secret S z x)) (box S W z k t (secret S z y))

def equalMsg (S : Setup P bits) (z : ℕ) : ℝ :=
  𝔼 x, 𝔼 y, eqWord (message S z (secret S z y)) (message S z (secret S z x))

def error (S : Setup P bits) (z : ℕ) (a f : Msg S z) (t : Coin S z) (x : Msg S z) : ℝ :=
  if S.actualFailure z (x,(a,f),t) then 1 else 0

theorem honest_mean (S : Setup P bits) (z : ℕ) :
    (𝔼 a, 𝔼 f, 𝔼 t, 𝔼 x, error S z a f t x) = (S.honestError z).toReal := by
  have atom (s : S.HonestCoins z) :
      S.honestLaw z {s} = 1 / (Fintype.card (S.HonestCoins z) : ℝ≥0∞) := by
    obtain ⟨x,⟨a,f⟩,t⟩ := s
    rw [Setup.honestLaw, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      uniform_singleton, uniform_singleton, uniform_singleton, uniform_singleton]
    simp [Setup.HonestCoins, Setup.PairCoins, Fintype.card_prod,
      one_div, ENNReal.mul_inv]
  have avg : (S.honestError z).toReal =
      𝔼 s : S.HonestCoins z, if S.actualFailure z s then (1 : ℝ) else 0 := by
    let bad := univ.filter fun s : S.HonestCoins z ↦ S.actualFailure z s
    have eq : {s | S.actualFailure z s = true} = (bad : Set (S.HonestCoins z)) := by
      ext s
      simp [bad]
    rw [Setup.honestError, eq, ← sum_measure_singleton, Fintype.expect_eq_sum_div_card]
    simp [atom, nsmul_eq_mul, bad, div_eq_mul_inv]
  rw [avg, expect_pair]
  simp only [expect_pair]
  change _ = 𝔼 x, 𝔼 a, 𝔼 f, 𝔼 t, error S z a f t x
  rw [expect_comm (f := fun x a ↦ 𝔼 f, 𝔼 t, error S z a f t x)]
  exact expect_congr rfl fun a _ ↦
    (expect_congr rfl fun f _ ↦ expect_comm _ _ _).trans (expect_comm _ _ _)

private theorem collision_point (S : Setup P bits) (W : Wire P) (z : ℕ)
    (a f : Msg S z) (t : Coin S z) (x y : Msg S z) :
    eqWord (box S W z (shared S z a f) t (secret S z x))
      (box S W z (shared S z a f) t (secret S z y)) ≤
      eqWord (message S z (secret S z y)) (message S z (secret S z x)) +
        error S z a f t x + error S z a f t y := by
  have ok (m : Msg S z) (h : ¬ S.actualFailure z (m,(a,f),t) = true) :
      let k := (P z).share ((S.pairs z).run f).value.1 (secret S z a)
      (P z).dec k ((P z).enc k (secret S z m) ((S.coins z).run t).value) =
        some (secret S z m) := by
    exact of_not_not (fun bad ↦ h ((S.actualFailure_iff z _).mpr bad))
  unfold error eqWord
  split
  · rename_i same
    simp only [box, shared, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at same
    by_cases hx : S.actualFailure z (x,(a,f),t) = true
    · simp only [hx, ite_true]
      split_ifs <;> norm_num
    by_cases hy : S.actualFailure z (y,(a,f),t) = true
    · simp only [hy, ite_true, hx]
      split_ifs <;> norm_num
    have h := ok x hx
    dsimp only at h
    rw [same, ok y hy] at h
    rw [Option.some.inj h]
    simp [hx, hy]
  · split_ifs <;> norm_num

theorem honest_collision (S : Setup P bits) (W : Wire P) (z : ℕ) :
    (𝔼 a, 𝔼 f, collision S W z (shared S z a f)) ≤
      equalMsg S z + (S.honestError z).toReal + (S.honestError z).toReal := by
  have h := expect_le_expect (s := univ) fun a _ ↦
    expect_le_expect (s := univ) fun f _ ↦ expect_le_expect (s := univ) fun t _ ↦
    expect_le_expect (s := univ) fun x _ ↦ expect_le_expect (s := univ) fun y _ ↦
    collision_point S W z a f t x y
  simpa only [expect_add_distrib, Fintype.expect_const, honest_mean, collision, equalMsg] using h

def sampleMessage (p : Inputs S W m q r) : ConditionalHKR.ReplyMap := fun v ↦
  (p.program.pair (v.1.1,v.2)).2

theorem sampleMessage_fast (p : Inputs S W m q r) :
    ConditionalHKR.ReplyFast (sampleMessage p) := by
  have hp := p.good.time.pair
  unfold ConditionalHKR.ReplyFast sampleMessage
  fun_prop

private theorem mean_bits {n : ℕ} (f : Bits n → ℝ) :
    (𝔼 x, f x) = Lottery.Retry.mean fun i ↦ f ((Lottery.AddressSampler.rank n).symm i) := by
  rw [Fintype.expect_equiv (Lottery.AddressSampler.rank n) f
    (fun i ↦ f ((Lottery.AddressSampler.rank n).symm i))
    (fun _ ↦ by rw [Equiv.symm_apply_apply]), Fintype.expect_eq_sum_div_card]
  simp [Lottery.Retry.mean]

theorem matched_eq (p : Inputs S W m q r) (z : ℕ) :
    ConditionalHKR.matched S W (fun n ↦ (S.pairs n).length) (sampleMessage p) z =
      equalMsg S z := by
  simp only [equalMsg, mean_bits, ConditionalHKR.matched, ConditionalHKR.tape, sampleMessage,
    p.good.keys z, Copies.pairAt, secret, eqWord]
  rfl

def probe (p : Inputs S W m q r) (z : ℕ) (w : Word) : ProbComp Bool := do
  let t ← BitString.sampleList (S.coins z).length
  let x ← gen p z
  let y ← gen p z
  let k := right w
  return decide (p.program.encrypt (((z,x.2),k),t) = p.program.encrypt (((z,y.2),k),t))

theorem probe_fast (p : Inputs S W m q r) : IsPPT encBool (probe p) := by
  have hp := p.size.pairs
  have hc := p.size.coins
  have hg := p.good.time.pair
  have he := p.good.time.encrypt
  realize_ppt [probe, gen]

private theorem bit (u v : Word) :
    (PMF.pure (decide (u = v)) true).toReal = eqWord u v := by
  simp [eqWord, PMF.pure_apply, apply_ite ENNReal.toReal]

private theorem frame_pair (x y : Word) : frame (x,y) = pair x y := rfl

private theorem sq_mean {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  simpa only [mul_one, one_pow, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ ↦ 1)

private theorem eqWord_mul (x y c : Word) :
    eqWord x c * eqWord y c ≤ eqWord x y := by
  unfold eqWord
  split_ifs <;> norm_num
  grind

private theorem sq_atom {X : Type} [Fintype X] (f : X → Word) (c : Word) :
    (𝔼 x, eqWord (f x) c)^2 ≤ 𝔼 x, 𝔼 y, eqWord (f x) (f y) := by
  rw [sq, expect_mul_expect]
  exact expect_le_expect fun x _ ↦ expect_le_expect fun y _ ↦ eqWord_mul _ _ _

def hit (S : Setup P bits) (W : Wire P) (z : ℕ)
    (target : Bits (bits z) → Coin S z → Word) : ℝ :=
  𝔼 k, 𝔼 t, 𝔼 x, eqWord (box S W z k t (secret S z x)) (target k t)

private theorem hit_sq (S : Setup P bits) (W : Wire P) (z : ℕ)
    (target : Bits (bits z) → Coin S z → Word) :
    hit S W z target ^ 2 ≤ 𝔼 k, collision S W z k := by
  refine (sq_mean _).trans (expect_le_expect fun k _ ↦ ?_)
  exact (sq_mean _).trans (expect_le_expect fun t _ ↦
    sq_atom (fun x ↦ box S W z k t (secret S z x)) (target k t))

private theorem sqrt_bound {x : ℝ} {b : ℝ≥0} (h : x^2 ≤ (b : ℝ)) :
    x ≤ (NNReal.sqrt b : ℝ) := by
  refine (le_abs_self x).trans ?_
  rw [← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe, NNReal.le_sqrt_iff_sq_le,
    ← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
  exact h

def atom (S : Setup P bits) (z : ℕ) (c : (P z).CT) : ℝ := by
  classical
  exact 𝔼 k : Bits (bits z), 𝔼 t : Coin S z, 𝔼 x,
    if (P z).enc ((S.key z).symm k) (secret S z x) ((S.coins z).run t).value = c
    then (1 : ℝ) else 0

theorem atom_eq (S : Setup P bits) (W : Wire P) (z : ℕ) (c : (P z).CT) :
    atom S z c = hit S W z (fun _ _ ↦ W.ct z c) := by
  classical
  simp [atom, hit, eqWord, box]

def peak (S : Setup P bits) (z : ℕ) : ℝ := ⨆ c, atom S z c

theorem peak_attained (S : Setup P bits) (z : ℕ) : ∃ c, peak S z = atom S z c := by
  classical
  let draw (j : Bits (bits z) × Coin S z × Msg S z) :=
    (P z).enc ((S.key z).symm j.1) (secret S z j.2.2) ((S.coins z).run j.2.1).value
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j ↦ atom S z (draw j)) univ_nonempty
  have bound (c : (P z).CT) : atom S z c ≤ atom S z (draw i) := by
    by_cases hc : ∃ j, draw j = c
    · obtain ⟨j,rfl⟩ := hc
      exact hi j (mem_univ _)
    have no (k : Bits (bits z)) (t : Coin S z) (x : Msg S z) :
        (P z).enc ((S.key z).symm k) (secret S z x) ((S.coins z).run t).value ≠ c :=
      fun h ↦ hc ⟨(k,t,x),h⟩
    have hz : atom S z c = 0 := by simp only [atom, no, ite_false, Fintype.expect_const]
    rw [hz]
    unfold atom
    exact expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦
      expect_nonneg fun _ _ ↦ by split <;> norm_num
  let _ : Nonempty (P z).CT := ⟨draw i⟩
  exact ⟨draw i, ciSup_eq_of_forall_le_of_forall_lt_exists_gt bound fun _ h ↦ ⟨draw i,h⟩⟩

section Random

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem probe_law (p : Inputs S W m q r) (z : ℕ) (b : Bool) :
    (JointRows.Bee.read (S := S) (w := W) b (probe p) z true).toReal =
      𝔼 a : Msg S z, 𝔼 f : Msg S z, 𝔼 k : Bits (bits z),
        collision S W z (if b then shared S z a f else k) := by
  unfold JointRows.Bee.read
  rw [← sample_key frame p.good.keys p.good.share]
  cases b <;>
    simp only [sampleKey, toss_eq, Crypto.distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, frame_pair, probe, right_pair,
      Bool.false_eq_true, ↓reduceIte, eval_tape, p.good.keys z, p.good.share z, Setup.enc,
      gen, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind,
      p.good.encrypt z, bit, collision, box, shared, secret]

theorem collision_small (p : Inputs S W m q r) (hk : HKR S W)
    (err : Negligible S.honestError) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → (𝔼 k, collision S W z k) ≤ (ε z : ℝ) := by
  obtain ⟨δ,hδ,h⟩ := ConditionalHKR.public_reply p hk p.size.pairs (sampleMessage_fast p)
  have hε : Crypto.Negligible (fun z ↦ (S.honestError z).toNNReal) :=
    (PPT.negligible_iff _).mpr (err.mono fun _ ↦ ENNReal.coe_toNNReal_le_self)
  have hgap : Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (JointRows.Bee.read (S := S) (w := W) true (probe p) z)
      (JointRows.Bee.read (S := S) (w := W) false (probe p) z)) := hk _ (probe_fast p)
  refine ⟨_, ((hδ.add hε).add hε).add hgap, ?_⟩
  intro z pos
  have he := h z pos
  rw [matched_eq] at he
  simp only [Pi.add_apply, NNReal.coe_add, ENNReal.coe_toNNReal_eq_toReal,
    Crypto.Game.coe_advantage, probe_law, ite_true,
    Bool.false_eq_true, ite_false, Fintype.expect_const]
  have ha := honest_collision S W z
  have had := neg_le_abs ((𝔼 a, 𝔼 f, collision S W z (shared S z a f)) - 𝔼 k, collision S W z k)
  linarith

theorem hit_small (p : Inputs S W m q r) (hk : HKR S W) (err : Negligible S.honestError) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → ∀ target, hit S W z target ≤ (ε z : ℝ) := by
  obtain ⟨δ,hδ,h⟩ := collision_small p hk err
  exact ⟨_, hδ.sqrt, fun z pos c ↦ sqrt_bound ((hit_sq S W z c).trans (h z pos))⟩

theorem atom_small (p : Inputs S W m q r) (hk : HKR S W) (err : Negligible S.honestError) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → ∀ c : (P z).CT,
        (𝔼 k, 𝔼 t, 𝔼 x, eqWord (box S W z k t (secret S z x)) (W.ct z c)) ≤ (ε z : ℝ) := by
  obtain ⟨δ,hδ,h⟩ := hit_small p hk err
  exact ⟨δ,hδ,fun z pos c ↦ h z pos (fun _ _ ↦ W.ct z c)⟩

theorem peak_small (p : Inputs S W m q r) (hk : HKR S W) (err : Negligible S.honestError) :
    Crypto.Negligible (fun z ↦ if 0 < bits z then (peak S z).toNNReal else 0) := by
  obtain ⟨ε,hε,h⟩ := hit_small p hk err
  refine Crypto.negligible_of_le hε fun z ↦ ?_
  split
  · rename_i pos
    obtain ⟨c,hc⟩ := peak_attained S z
    rw [hc, atom_eq S W z c]
    exact Real.toNNReal_le_iff_le_coe.mpr (h z pos _)
  · exact zero_le

end Random

namespace Published

open Cslib.Crypto (TwoStage encMessagePair MessagePair)
variable {n : ℕ → ℕ} {g : ℕ × Word → Word} {s : ∀ z, Bits (n z) → (P z).SK}

def stage (p : Inputs S W m q r) (n : ℕ → ℕ) (g : ℕ × Word → Word) (z : ℕ) : Stage Word where
  choose _ := do
    let i ← BitString.sampleList (n z)
    let y := g (z,i)
    let c ← drawCipher S p.program z y
    let x ← gen p z
    return (⟨x.2,y⟩,c)
  guess c d := return decide (d = c)

theorem stage_fast (p : Inputs S W m q r) (hn : ComputableInPolyTime n encUnary encUnary)
    (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool encBits (stage p n g) := by
  have hp := p.size.pairs
  have hgen := p.good.time.pair
  have he := draw_cipher_time p.size.secret p.size.coins p.good.time
  constructor
  · realize_ppt [stage,gen]
  · realize_ppt [stage]

def sameRate (S : Setup P bits) (W : Wire P) (z : ℕ) (s : (P z).SK) : ℝ :=
  𝔼 k, 𝔼 t, 𝔼 l, 𝔼 u, eqWord (box S W z l u s) (box S W z k t s)

theorem repeat_bound (S : Setup P bits) (W : Wire P) (z : ℕ) (s : (P z).SK) (c : Word) :
    (𝔼 k, 𝔼 t, eqWord (box S W z k t s) c)^2 ≤ sameRate S W z s := by
  have h := sq_atom (fun x : Bits (bits z) × Coin S z ↦ box S W z x.1 x.2 s) c
  rw [expect_comm univ univ (fun x y : Bits (bits z) × Coin S z ↦
    eqWord (box S W z x.1 x.2 s) (box S W z y.1 y.2 s))] at h
  simpa only [expect_pair, sameRate] using h

variable (hs : ∀ z i, g (z,List.ofFn i) = message S z (s z i))
include hs

theorem valid_stage (p : Inputs S W m q r) (z : ℕ) : Legal (valid S z) (stage p n g z) := by
  intro a ha
  simp only [stage, gen, drawCipher, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, BitString.uniformList, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_apply, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ha
  simp only [hs, p.good.keys z, valid_message, Bool.and_self]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def outcome (p : Inputs S W m q r) (n : ℕ → ℕ) (g : ℕ × Word → Word) (b : Bool) (z : ℕ) :=
  play (valid S z) (encrypt S W.ciphertext z) (stage p n g z) b

theorem law (p : Inputs S W m q r) (b : Bool) (z : ℕ) :
    outcome p n g b z = (ProbComp.eval ((stage p n g z).choose [])).bind fun x ↦
      (ProbComp.eval (drawCipher S p.program z (x.1.select b))).bind fun c ↦
        ProbComp.eval ((stage p n g z).guess x.2 c) := by
  unfold outcome play
  refine PMF.bind_congr_on_support _ _ _ fun x hx ↦ ?_
  have ok := valid_stage hs p z x hx
  have hm : valid S z (x.1.select b) = true := by
    cases b
    · exact (Bool.and_eq_true_iff.mp ok).1
    · exact (Bool.and_eq_true_iff.mp ok).2
  rw [ite_eq_left ok, draw_cipher_law, sample_cipher p.good.encrypt z _ hm]

theorem same (p : Inputs S W m q r) (z : ℕ) :
    (outcome p n g true z true).toReal = 𝔼 i, sameRate S W z (s z i) := by
  rw [law hs]
  simp only [stage, gen, drawCipher, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, MessagePair.select_true,
    eval_tape, hs, p.good.encrypt z, bit, Fintype.expect_const, sameRate, box]

theorem independent (p : Inputs S W m q r) (z : ℕ) :
    (outcome p n g false z true).toReal =
      𝔼 i, 𝔼 k, 𝔼 t, hit S W z (fun _ _ ↦ box S W z k t (s z i)) := by
  rw [law hs]
  simp only [stage, gen, drawCipher, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, MessagePair.select_false,
    eval_tape, hs, p.good.keys z, p.good.encrypt z, bit, hit, box, secret]
  refine expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ ?_
  exact (expect_comm _ _ _).trans (expect_congr rfl fun _ _ ↦ expect_comm _ _ _)

variable [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem repeat_small (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hn : ComputableInPolyTime n encUnary encUnary)
    (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → (𝔼 i, sameRate S W z (s z i)) ≤ (ε z : ℝ) := by
  obtain ⟨δ,hδ,h⟩ := hit_small p hk err
  have hgap : Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (outcome p n g true z) (outcome p n g false z)) :=
    se Word encBits _ (stage_fast p hn hg)
  refine ⟨_, hδ.add hgap, ?_⟩
  intro z pos
  rw [← same hs p, Pi.add_apply, NNReal.coe_add, Crypto.Game.coe_advantage]
  have alt : (outcome p n g false z true).toReal ≤ (δ z : ℝ) := by
    rw [independent hs]
    have av := expect_le_expect (s := univ) fun i _ ↦
      expect_le_expect (s := univ) fun k _ ↦ expect_le_expect (s := univ) fun t _ ↦
      h z pos (fun _ _ ↦ box S W z k t (s z i))
    simpa only [Fintype.expect_const] using av
  rw [Crypto.Game.coe_succProbability, Crypto.Game.coe_succProbability]
  linarith [le_abs_self ((outcome p n g true z true).toReal - (outcome p n g false z true).toReal)]

theorem hit_small (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hn : ComputableInPolyTime n encUnary encUnary)
    (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → ∀ target : Bits (n z) → Word,
        (𝔼 i, 𝔼 k, 𝔼 t, eqWord (box S W z k t (s z i)) (target i)) ≤ (ε z : ℝ) := by
  obtain ⟨δ,hδ,h⟩ := repeat_small hs p hk se err hn hg
  refine ⟨_, hδ.sqrt, fun z pos target ↦ sqrt_bound ?_⟩
  exact (sq_mean _).trans ((expect_le_expect fun i _ ↦
    repeat_bound S W z (s z i) (target i)).trans (h z pos))

omit hs

theorem fixed (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (v : ∀ z, (P z).SK)
    (hv : ComputableInPolyTime (fun z ↦ message S z (v z)) encUnary encBits) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → ∀ c : Word,
        (𝔼 k, 𝔼 t, eqWord (box S W z k t (v z)) c) ≤ (ε z : ℝ) := by
  have hg := hv.comp (ComputableInPolyTime.fst encUnary encBits)
  obtain ⟨ε,hε,h⟩ := hit_small (n := fun _ ↦ 0) (s := fun z _ ↦ v z)
    (g := fun i ↦ message S i.1 (v i.1)) (fun _ _ ↦ rfl) p hk se err (.const 0) hg
  refine ⟨ε,hε,fun z pos c ↦ ?_⟩
  simpa only [Fintype.expect_const] using h z pos (fun _ ↦ c)

theorem honest (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) :
    ∃ ε : ℕ → ℝ≥0, Crypto.Negligible ε ∧
      ∀ z, 0 < bits z → ∀ target : Msg S z → Word,
        (𝔼 i, 𝔼 k, 𝔼 t, eqWord (box S W z k t (secret S z i)) (target i)) ≤ (ε z : ℝ) := by
  refine hit_small (n := fun z ↦ (S.pairs z).length) (s := secret S)
    (g := fun i ↦ (p.program.pair i).2) ?_ p hk se err p.size.pairs p.good.time.pair.snd'
  intro z i
  rw [p.good.keys z]
  rfl

end Published

#print axioms Msg
#print axioms Coin
#print axioms secret
#print axioms shared
#print axioms box
#print axioms eqWord
#print axioms collision
#print axioms equalMsg
#print axioms error
#print axioms honest_mean
#print axioms collision_point
#print axioms honest_collision
#print axioms sampleMessage
#print axioms sampleMessage_fast
#print axioms mean_bits
#print axioms matched_eq
#print axioms probe
#print axioms probe_fast
#print axioms bit
#print axioms frame_pair
#print axioms sq_mean
#print axioms eqWord_mul
#print axioms sq_atom
#print axioms hit
#print axioms hit_sq
#print axioms sqrt_bound
#print axioms atom
#print axioms atom_eq
#print axioms peak
#print axioms peak_attained
#print axioms probe_law
#print axioms collision_small
#print axioms hit_small
#print axioms atom_small
#print axioms peak_small
#print axioms Published.stage
#print axioms Published.stage_fast
#print axioms Published.sameRate
#print axioms Published.repeat_bound
#print axioms Published.valid_stage
#print axioms Published.outcome
#print axioms Published.law
#print axioms Published.same
#print axioms Published.independent
#print axioms Published.repeat_small
#print axioms Published.hit_small
#print axioms Published.fixed
#print axioms Published.honest

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.CipherAtom

end
