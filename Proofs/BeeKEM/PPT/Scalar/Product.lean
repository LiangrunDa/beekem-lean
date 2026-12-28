module

public import Proofs.BeeKEM.PPT.Scalar.Transfer
public import Proofs.BeeKEM.Security.PhaseCostPruneActual
public import Proofs.BeeKEM.PPT.Frontier.Deterministic

@[expose] public section

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret MeasureTheory
open Live.Phase.Learning.Meter (Fair)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (finite finite_preserving finite_prod)
open scoped ENNReal

variable {P : Suite} {n b c : ℕ}

abbrev headWidth (n b : ℕ) := b + n*b
abbrev width (n b : ℕ) := headWidth n b + n*b

theorem headWidth_eq (n b : ℕ) : headWidth n b = (n+1)*b := by
  simp [headWidth, Nat.add_mul, Nat.add_comm]

theorem width_eq (n b : ℕ) : width n b = (2*n+1)*b := by
  simp [width, headWidth, Nat.add_mul, two_mul, Nat.add_assoc, Nat.add_comm]

def cut (a b : ℕ) : Bits (a+b) ≃ Bits a × Bits b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)

def vector (n b : ℕ) : Bits (n*b) ≃ Tail n b :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin n) (Fin b) Bool)

def headEquiv (n b : ℕ) : (Addresses n → Bits b) ≃ Head n b where
  toFun f := (f none, fun i => f (some i))
  invFun := getHead
  left_inv f := by funext i; cases i <;> rfl
  right_inv h := rfl

def splitHead (n b : ℕ) : Bits (headWidth n b) ≃ Head n b :=
  (cut b (n*b)).trans ((Equiv.refl _).prodCongr (vector n b))

def tapes (n b : ℕ) : Bits (headWidth n b) ≃ (Addresses n → Bits b) :=
  (splitHead n b).trans (headEquiv n b).symm

def blocks (n b : ℕ) : Bits (width n b) ≃ Block n b :=
  (cut (headWidth n b) (n*b)).trans ((splitHead n b).prodCongr (vector n b))

structure Payload (P : Suite) (n b : ℕ) where
  D : ℕ
  N : ℕ
  length : ℕ
  seed : Bits length → Seed P D N
  write : Packet P D N → Tail n b

abbrev tapeWidth (H : Payload P n b) (c : ℕ) := headWidth n c + H.length

def coinTapes (H : Payload P n b) (c : ℕ) :
    Bits (tapeWidth H c) ≃ (Addresses n → Bits c) × Bits H.length :=
  (cut (headWidth n c) H.length).trans ((tapes n c).prodCongr (Equiv.refl _))

def collect {α : Type} (f : Addresses n → Option α) : Option (Addresses n → α) :=
  if ok : ∀ i, (f i).isSome then some (fun i => (f i).get (ok i)) else none

theorem collect_iff {α : Type} (f : Addresses n → Option α) (m : Addresses n → α) :
    collect f = some m ↔ ∀ i, f i = some (m i) := by
  unfold collect
  split
  · next ok =>
      rw [Option.some.injEq, funext_iff]
      exact forall_congr' fun i => by
        rw [← Option.some.injEq, Option.some_get]
  · next bad =>
      exact iff_of_false (by simp) fun h => bad fun i => by simp [h]

def decrypt (e : P.DK ≃ Bits b) (k : Block n b) (y : Cipher P n b) :
    Option (Private P n) :=
  collect fun i => P.dec (e.symm (getHead k.1 i)) (y.1 i)

abbrev suite (e : P.DK ≃ Bits b) (coins : Bits c → P.Coins) (H : Payload P n b) : Suite where
  PK := Public P n
  SK := Private P n
  DK := Block n b
  CT := Cipher P n b
  Coins := Bits (tapeWidth H c)
  eqPK := inferInstance
  share a s := pack (table e a s)
  enc k m x :=
    let u := coinTapes H c x
    enclose e k m (coins ∘ u.1) (H.seed u.2) H.write
  dec := decrypt e

def keys (e : P.DK ≃ Bits b) (coins : Bits c → P.Coins) (H : Payload P n b)
    (K : Keys P) : Keys (suite e coins H) where
  sk a := K.sk ∘ a
  symmetry a f := symmetric K e f a

theorem head_share (e : P.DK ≃ Bits b) (a : Public P n) (s : Private P n)
    (i : Addresses n) :
    e.symm (getHead (pack (table e a s)).1 i) = P.share (a i) (s i) := by
  cases i <;> simp [getHead, pack, table]

theorem roundTrip (e : P.DK ≃ Bits b) (coins : Bits c → P.Coins) (H : Payload P n b)
    (a : Public P n) (s m : Private P n) (x : Bits (tapeWidth H c)) :
    let Q := suite e coins H
    let k := Q.share a s
    Q.dec k (Q.enc k m x) = some m ↔
      ∀ i, let d := P.share (a i) (s i)
           P.dec d (P.enc d (m i) (coins ((coinTapes H c x).1 i))) = some (m i) := by
  change decrypt e (pack (table e a s))
    (enclose e (pack (table e a s)) m (coins ∘ (coinTapes H c x).1)
      (H.seed (coinTapes H c x).2) H.write) = some m ↔ _
  rw [decrypt, collect_iff]
  simp only [head_share, enclose, Function.comp_apply]

def bringFirst (i : Addresses n) (b : ℕ) :
    Bits (headWidth n b) ≃ Bits b × Bits (n*b) :=
  (tapes n b).trans <|
    (Equiv.arrowCongr (Equiv.swap none i).symm (Equiv.refl _)).trans <|
      (headEquiv n b).trans ((Equiv.refl _).prodCongr (vector n b).symm)

theorem tapes_law (n b : ℕ) :
    MeasurePreserving (tapes n b) (uniform (headWidth n b))
      (Measure.pi (fun _ : Addresses n => uniform b)) := by
  have eq : finite (Addresses n → Bits b) = Measure.pi (fun _ : Addresses n => uniform b) := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.pi_singleton]
    simp [finite, uniform, ENNReal.inv_pow]
  rw [← eq]
  exact finite_preserving _

theorem coins_law (H : Payload P n b) (c : ℕ) :
    MeasurePreserving (coinTapes H c) (uniform (tapeWidth H c))
      ((Measure.pi (fun _ : Addresses n => uniform c)).prod (uniform H.length)) := by
  have h := finite_preserving (cut (headWidth n c) H.length)
  rw [← finite_prod] at h
  exact ((tapes_law n c).prod (MeasurePreserving.id _)).comp h

theorem tape_law (n b : ℕ) (i : Addresses n) :
    MeasurePreserving (fun x => tapes n b x i) (uniform (headWidth n b)) (uniform b) := by
  have h := finite_preserving (bringFirst i b)
  rw [← finite_prod] at h
  have eq : (fun x => tapes n b x i) = Prod.fst ∘ bringFirst i b := by
    funext x
    change tapes n b x i = tapes n b x ((Equiv.swap none i) none)
    rw [Equiv.swap_apply_left]
  rw [eq]
  exact (measurePreserving_fst (ν := uniform (n*b))).comp h

theorem coin_law (H : Payload P n b) (c : ℕ) (i : Addresses n) :
    MeasurePreserving (fun x => (coinTapes H c x).1 i)
      (uniform (tapeWidth H c)) (uniform c) := by
  have h := finite_preserving (cut (headWidth n c) H.length)
  rw [← finite_prod] at h
  exact (tape_law n c i).comp ((measurePreserving_fst (ν := uniform H.length)).comp h)

def encode (e : P.SK ↪ Bits b) (s : Private P n) : Bits (width n b) :=
  (blocks n b).symm (headEquiv n b (e ∘ s), fun _ _ => false)

def decode (d : Bits b → P.SK) (x : Bits (width n b)) : Private P n :=
  d ∘ getHead (blocks n b x).1

theorem parse (e : P.SK ↪ Bits b) (d : Bits b → P.SK) (h : Function.LeftInverse d e) :
    Function.LeftInverse (decode (n := n) d) (encode e) := by
  intro s
  funext i
  simp only [decode, encode, Equiv.apply_symm_apply, Function.comp_apply]
  cases i <;> exact h _

def embedding (e : P.SK ↪ Bits b) (d : Bits b → P.SK) (h : Function.LeftInverse d e) :
    Private P n ↪ Bits (width n b) :=
  ⟨encode e, (parse e d h).injective⟩

def pairs (F : Fair (Batch.Pair P)) (n : ℕ) : Fair (Public P n × Private P n) where
  length := headWidth n F.length
  run x :=
    let u := fun i => F.run (tapes n F.length x i)
    ⟨(fun i => (u i).value.1, fun i => (u i).value.2),
      headWidth n F.length + (∑ i, (u i).steps) + n + 1⟩

section Family

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z))

abbrev family (z : ℕ) : Suite :=
  suite (S.key z) (fun v => ((S.coins z).run v).value) (H z)

def setup : Setup (family S H) (fun z => width (copies z) (bits z)) where
  K z := keys (S.key z) (fun v => ((S.coins z).run v).value) (H z) (S.K z)
  pairs z := pairs (S.pairs z) (copies z)
  coins z := Fair.identity (tapeWidth (H z) (S.coins z).length)
  pointwise z x := by
    funext i
    exact S.pointwise z (tapes (copies z) (S.pairs z).length x i)
  e z := embedding (S.e z) (S.decode z) (S.parse z)
  decode z := decode (S.decode z)
  parse z := parse (S.e z) (S.decode z) (S.parse z)
  key z := (blocks (copies z) (bits z)).symm
  inverseSteps z _ := width (copies z) (bits z) + 1

def projectCoins (z : ℕ) (i : Addresses (copies z)) :
    (setup S H).HonestCoins z → S.HonestCoins z :=
  let f := fun x => tapes (copies z) (S.pairs z).length x i
  let g := fun x => (coinTapes (H z) (S.coins z).length x).1 i
  Prod.map f (Prod.map (Prod.map f f) g)

theorem projectCoins_law (z : ℕ) (i : Addresses (copies z)) :
    MeasurePreserving (projectCoins S H z i) ((setup S H).honestLaw z) (S.honestLaw z) := by
  have p := tape_law (copies z) (S.pairs z).length i
  exact p.prod ((p.prod p).prod (coin_law (H z) (S.coins z).length i))

theorem actualFailure_iff (z : ℕ) (x : (setup S H).HonestCoins z) :
    (setup S H).actualFailure z x = true ↔
      ∃ i : Addresses (copies z), S.actualFailure z (projectCoins S H z i x) = true := by
  let y := (setup S H).actual z x
  have h := roundTrip (S.key z) (fun v => ((S.coins z).run v).value) (H z)
    y.2.1.2 y.2.1.1.2 y.1.2 y.2.2
  refine ((setup S H).actualFailure_iff z x).trans ((not_congr h).trans (not_forall.trans ?_))
  exact exists_congr fun i => (S.actualFailure_iff z (projectCoins S H z i x)).symm

theorem honestError_le (z : ℕ) :
    (setup S H).honestError z ≤ ((copies z + 1 : ℕ) : ℝ≥0∞) * S.honestError z := by
  let E := {s | S.actualFailure z s = true}
  let E' := fun i => projectCoins S H z i ⁻¹' E
  have eq : {x | (setup S H).actualFailure z x = true} = ⋃ i, E' i := by
    ext x
    rw [Set.mem_ofPred_eq, actualFailure_iff, Set.mem_iUnion]
    rfl
  have item (i) : (setup S H).honestLaw z (E' i) = S.honestError z :=
    (projectCoins_law S H z i).measure_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet
  rw [Setup.honestError, eq]
  refine (measure_iUnion_fintype_le _ E').trans_eq ?_
  simp only [item, Finset.sum_const, Finset.card_univ, Addresses,
    Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]

theorem honestError (poly : PolyBound copies) (ok : Negligible S.honestError) :
    Negligible (setup S H).honestError :=
  (ok.mul_poly (poly.add (PolyBound.const 1))).mono (honestError_le S H)

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open PPT.Frontier (Sizes)

theorem sizes {m q r : ℕ → ℕ} (orig : Sizes S m q r)
    (hc : ComputableInPolyTime copies encUnary encUnary)
    (hh : ComputableInPolyTime (fun z => (H z).length) encUnary encUnary) :
    Sizes (setup S H) m q r where
  members := orig.members
  queries := orig.queries
  privateBits := orig.privateBits
  secret := unary_add' (unary_add' orig.secret (unary_mul' hc orig.secret))
    (unary_mul' hc orig.secret)
  pairs := unary_add' orig.pairs (unary_mul' hc orig.pairs)
  coins := unary_add' (unary_add' orig.coins (unary_mul' hc orig.coins)) hh

open PPT (Word Wire)
open PPT.Frontier (CoinCodec)

def wordArray {α : Type} (n : ℕ) (e : α ↪ Word) : (Addresses n → α) ↪ Word where
  toFun a := encList encBits (List.ofFn fun i => e (a (finSuccEquiv n i)))
  inj' := by
    intro a b eq
    have h := List.ofFn_injective ((encList encBits).injective eq)
    funext i
    obtain ⟨j,rfl⟩ := (finSuccEquiv n).surjective i
    exact e.injective (congrFun h j)

def tailWord (n b : ℕ) : Tail n b ↪ Word :=
  (vector n b).symm.toEmbedding.trans ⟨List.ofFn, List.ofFn_injective⟩

def wire (W : Wire R) : Wire (family S H) where
  pk z := wordArray (copies z) (W.pk z)
  ct z := ((wordArray (copies z) (W.ct z)).prodMap (tailWord (copies z) (bits z))).trans
    (encProd encBits encBits)

def codec : CoinCodec (setup S H) where
  code _ := ⟨List.ofFn, List.ofFn_injective⟩
  write := Prod.snd
  time := ComputableInPolyTime.snd encUnary encBits
  value _ _ := rfl

theorem seal_correct (W : Wire R) (C : PPT.Local)
    (correct : PPT.EncryptCorrect (setup S H) (wire S H W) C) :
    PPT.Frontier.SealCorrect (setup S H) (wire S H W) (codec S H) C.encrypt := by
  intro z x k t
  have eq := correct z x ((setup S H).enc z k) t
  simp only [Setup.enc, Equiv.symm_apply_apply] at eq
  exact eq

section Laws

variable [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]
    [∀ z, MeasurableSpace (R z).DK] [∀ z, MeasurableSpace (R z).Coins]

theorem pairs_law (z : ℕ) :
    MeasurePreserving
      (fun x : Batch.Pair (family S H z) => fun i : Addresses (copies z) => (x.1 i, x.2 i))
      (((setup S H).S z).pairs) (Measure.pi (fun _ : Addresses (copies z) => (S.S z).pairs)) := by
  let f := fun x : Batch.Pair (family S H z) => fun i : Addresses (copies z) => (x.1 i, x.2 i)
  have mf : Measurable f := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have all := measurePreserving_pi
    (fun _ : Addresses (copies z) => uniform (S.pairs z).length)
    (fun _ => (S.S z).pairs) (f := fun _ w => ((S.pairs z).run w).value)
    (fun _ => Setup.exact_distribution _)
  refine ⟨mf, ?_⟩
  change ((uniform ((setup S H).pairs z).length).map
      (fun w => (((setup S H).pairs z).run w).value)).map f = _
  rw [Measure.map_map mf (measurable_of_finite _)]
  exact (all.comp (tapes_law _ _)).map_eq

theorem header_law (z : ℕ) :
    MeasurePreserving
      (fun x : (family S H z).Coins =>
        let v := coinTapes (H z) (S.coins z).length x
        (fun i => ((S.coins z).run (v.1 i)).value, v.2))
      (((setup S H).S z).coins)
      ((Measure.pi (fun _ : Addresses (copies z) => (S.S z).coins)).prod
        (uniform (H z).length)) := by
  have all := measurePreserving_pi
    (fun _ : Addresses (copies z) => uniform (S.coins z).length)
    (fun _ => (S.S z).coins) (f := fun _ w => ((S.coins z).run w).value)
    (fun _ => Setup.exact_distribution _)
  have raw : ((setup S H).S z).coins = uniform (tapeWidth (H z) (S.coins z).length) :=
    Measure.map_id
  rw [raw]
  exact (all.prod (MeasurePreserving.id _)).comp (coins_law _ _)

end Laws

theorem keys_law (z : ℕ) [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK] :
    ((setup S H).S z).keys = finite (Block (copies z) (bits z)) :=
  (finite_preserving (blocks (copies z) (bits z))).map_eq

end Family

end Proofs.BeeKEM.Security.ScalarTransfer.Product

end
