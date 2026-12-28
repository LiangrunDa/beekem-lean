module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import Proofs.BeeKEM.PPT.Scalar.Transfer
public import Proofs.BeeKEM.PPT.Scalar.Product
public import Proofs.BeeKEM.PPT.Frontier.Accept
public import Proofs.BeeKEM.Security.LotteryCostDraw

@[expose] public section

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret Finset Oracle.OneKey.Meter
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open scoped BigOperators

variable {P : Suite} {n b : ℕ} {T : Type}

abbrev Rows (n : ℕ) (T : Type) := (Addresses n → T) × (Addresses n → T)

def splice (k : Slot n) (s : T × T) (r : Rows n T) : Rows n T :=
  (Function.update r.1 (edge k).2 s.1, Function.update r.2 (edge k).1 s.2)

def exchange (k : Slot n) (p : (T × T) × Rows n T) : (T × T) × Rows n T :=
  ((p.2.1 (edge k).2, p.2.2 (edge k).1), splice k p.1 p.2)

theorem exchange_twice (k : Slot n) (p : (T × T) × Rows n T) :
    exchange k (exchange k p) = p := by
  simp [exchange, splice, Function.update_idem]

theorem exchange_law [Fintype T] (k : Slot n) (g : T × T → Rows n T → ℝ) :
    (𝔼 s : T × T, 𝔼 r : Rows n T,
        g (r.1 (edge k).2, r.2 (edge k).1) (splice k s r)) =
    𝔼 s, 𝔼 r, g s r := by
  let e : Equiv.Perm ((T × T) × Rows n T) :=
    ⟨exchange k, exchange k, exchange_twice k, exchange_twice k⟩
  have eq := Fintype.expect_equiv e (fun p ↦ g (exchange k p).1 (exchange k p).2)
    (fun p ↦ g p.1 p.2) (fun _ ↦ rfl)
  rw [uniform_product, uniform_product (fun p ↦ g p.1 p.2)] at eq
  exact eq

theorem splice_law [Fintype T] [Nonempty T] (k : Slot n) (g : Rows n T → ℝ) :
    (𝔼 s : T × T, 𝔼 r, g (splice k s r)) = 𝔼 r, g r := by
  simpa only [Fintype.expect_const] using exchange_law k (fun _ ↦ g)

abbrev Score (P : Suite) (n b : ℕ) := Public P n → Public P n → Block n b → ℝ

variable (pair : T → Batch.Pair P)

def pub (r : Addresses n → T) : Public P n := fun i ↦ (pair (r i)).1

def fromLocal (k : Slot n) (r : Rows n T) : Access P k where
  left i _ := (pair (r.2 i)).2
  right j _ := (pair (r.1 j)).2

def simulate (e : P.DK ≃ Bits b) (g : Score P n b) (k : Slot n)
    (x : Input P) (r : Rows n T) (u : Block n b) : ℝ :=
  let f := Function.update (pub pair r.1) (edge k).2 x.focus
  let a := Function.update (pub pair r.2) (edge k).1 x.recipient
  g f a (body e a f k (fromLocal pair k r) u (e x.tested))

def draw (e : P.DK ≃ Bits b) (mode : Bool) (s : T × T) (y : Bits b) : Input P :=
  challenge mode ((pair s.1, pair s.2), e.symm y)

def stage (K : Keys P) (e : P.DK ≃ Bits b) (g : Score P n b) (k : Slot n)
    (mode : Bool) (r : Rows n T) (u : Block n b) (y : Bits b) : ℝ :=
  let f := pub pair r.1
  let a := pub pair r.2
  let val := if mode then table e a (K.sk ∘ f) (edge k).1 (edge k).2 else y
  g f a (body e a f k (outside K a f k) u val)

theorem pub_update (v : Addresses n → T) (i : Addresses n) (s : T) :
    pub pair (Function.update v i s) = Function.update (pub pair v) i (pair s).1 := by
  funext j
  by_cases h : j = i
  · simp [pub, h]
  · simp [pub, Function.update_of_ne h]

variable (K : Keys P) (ok : ∀ s, K.sk (pair s).1 = (pair s).2)
include ok

theorem access_splice (k : Slot n) (s : T × T) (r : Rows n T) :
    fromLocal pair k r =
      outside K (pub pair (splice k s r).2) (pub pair (splice k s r).1) k := by
  unfold fromLocal outside
  congr 1
  · funext i hi
    simp [pub, splice, Function.update_of_ne hi, ok]
  · funext j hj
    simp [pub, splice, Function.update_of_ne hj, ok]

theorem simulate_splice (e : P.DK ≃ Bits b) (g : Score P n b) (k : Slot n)
    (mode : Bool) (s : T × T) (y : Bits b) (r : Rows n T) (u : Block n b) :
    simulate pair e g k (draw pair e mode s y) r u =
      stage pair K e g k mode (splice k s r) u y := by
  rw [simulate, access_splice pair K ok k s]
  cases mode <;>
    simp [draw, challenge, stage, splice, pub_update, table, ok]

variable [Fintype T] [Nonempty T]

def external (e : P.DK ≃ Bits b) (mode : Bool) (test : Input P → ℝ) : ℝ :=
  𝔼 s : T × T, 𝔼 y, test (draw pair e mode s y)

def single (e : P.DK ≃ Bits b) (g : Score P n b) (k : Slot n) (x : Input P) : ℝ :=
  𝔼 r : Rows n T, 𝔼 u, simulate pair e g k x r u

theorem single_law (e : P.DK ≃ Bits b) (g : Score P n b) (k : Slot n) (mode : Bool) :
    external pair e mode (single pair e g k) =
      𝔼 r : Rows n T, 𝔼 u, 𝔼 y, stage pair K e g k mode r u y := by
  unfold external single
  simp_rw [simulate_splice pair K ok]
  refine Eq.trans ?_ (splice_law k (fun r ↦ 𝔼 u, 𝔼 y, stage pair K e g k mode r u y))
  refine expect_congr rfl fun s _ ↦ ?_
  rw [expect_comm]
  exact expect_congr rfl fun r _ ↦ expect_comm _ _ _

def productLaw (e : P.DK ≃ Bits b) (mode : Bool) (g : Score P n b) : ℝ :=
  𝔼 r : Rows n T, 𝔼 u : Block n b,
    let f := pub pair r.1
    let a := pub pair r.2
    let d := pack (table e a (fun j ↦ (pair (r.1 j)).2))
    g f a (if mode then d else u)

theorem product_sum (e : P.DK ≃ Bits b) (g : Score P n b) :
    productLaw pair e true g - productLaw pair e false g =
      ∑ k : Slot n,
        (external pair e true (single pair e g k) - external pair e false (single pair e g k)) := by
  simp only [single_law pair K ok, productLaw, ite_true, Bool.false_eq_true, ite_false,
    Fintype.expect_const]
  simp_rw [← expect_sub_distrib, ← expect_sum_comm]
  refine expect_congr rfl fun r _ ↦ ?_
  have priv : (fun j ↦ (pair (r.1 j)).2) = K.sk ∘ pub pair r.1 := by
    funext j
    exact (ok _).symm
  rw [priv]
  simpa only [stage, ite_true, Bool.false_eq_true, ite_false, Fintype.expect_const,
    expect_sum_comm, expect_sub_distrib] using
    key_transfer K e (pub pair r.2) (pub pair r.1) (g (pub pair r.1) (pub pair r.2))

omit ok [Nonempty T] in
theorem external_average {ι : Type} [Fintype ι] (e : P.DK ≃ Bits b) (mode : Bool)
    (f : ι → Input P → ℝ) :
    external pair e mode (fun x ↦ 𝔼 i, f i x) = 𝔼 i, external pair e mode (f i) := by
  unfold external
  rw [expect_comm (f := fun i s ↦ 𝔼 y, f i (draw pair e mode s y))]
  exact expect_congr rfl fun s _ ↦ expect_comm _ _ _

theorem uniform_gap (e : P.DK ≃ Bits b) (g : Score P n b) :
    let test := fun x ↦ 𝔼 k, single pair e g k x
    productLaw pair e true g - productLaw pair e false g =
      ((2*n+1 : ℕ) : ℝ) * (external pair e true test - external pair e false test) := by
  dsimp only
  rw [product_sum pair K ok, external_average, external_average, ← expect_sub_distrib]
  simpa only [Slot, Fintype.card_fin] using
    (Fintype.card_mul_expect (fun k ↦
      external pair e true (single pair e g k) - external pair e false (single pair e g k))).symm

omit ok in
theorem padded_sum {m w : ℕ} (h : m ≤ 2^w) (f : Fin m → ℝ) :
    (∑ t : Bits w, if p : (rank w t).val < m then f ⟨(rank w t).val, p⟩ else 0) =
      ∑ i, f i := by
  let v (j : ℕ) := if p : j < m then f ⟨j,p⟩ else 0
  have trunc : (∑ j ∈ range (2^w), v j) = ∑ j ∈ range m, v j := by
    symm
    refine sum_subset (range_mono h) fun j _ hj ↦ ?_
    simp only [v, dite_eq_right (show ¬j < m from mt mem_range.mpr hj)]
  calc
    _ = ∑ j : Fin (2^w), v j.val := (rank w).sum_comp (fun j ↦ v j.val)
    _ = ∑ j ∈ range (2^w), v j := Fin.sum_univ_eq_sum_range v _
    _ = ∑ j : Fin m, v j.val := trunc.trans (Fin.sum_univ_eq_sum_range v _).symm
    _ = _ := sum_congr rfl fun j _ ↦ by simp [v]

def padded (e : P.DK ≃ Bits b) (g : Score P n b) {w : ℕ}
    (t : Bits w) (x : Input P) : ℝ :=
  if h : (rank w t).val < 2*n+1 then single pair e g ⟨(rank w t).val,h⟩ x else 0

omit ok [Nonempty T] in
theorem padded_value (e : P.DK ≃ Bits b) (g : Score P n b) {w : ℕ}
    (h : 2*n+1 ≤ 2^w) (mode : Bool) :
    ((2^w : ℕ) : ℝ) * external pair e mode (fun x ↦ 𝔼 t : Bits w, padded pair e g t x) =
      ∑ k : Slot n, external pair e mode (single pair e g k) := by
  rw [external_average, ← IdealSecret.card w, Fintype.card_mul_expect,
    ← padded_sum h (fun k ↦ external pair e mode (single pair e g k))]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht : (rank w t).val < 2*n+1
  · simp [padded, ht, external]
  · simp [padded, ht, external]

theorem padded_gap (e : P.DK ≃ Bits b) (g : Score P n b) {w : ℕ}
    (h : 2*n+1 ≤ 2^w) :
    let test := fun x ↦ 𝔼 t : Bits w, padded pair e g t x
    productLaw pair e true g - productLaw pair e false g =
      ((2^w : ℕ) : ℝ) * (external pair e true test - external pair e false test) := by
  dsimp only
  rw [product_sum pair K ok, mul_sub, padded_value pair e g h, padded_value pair e g h,
    sum_sub_distrib]

omit ok in
theorem pad_bound (d : ℕ) : 2 ^ Nat.clog 2 (2*d+1) < 2 * (2*d+1) := by
  by_cases h : d = 0
  · simp [h]
  have ht : 1 < 2*d+1 := by omega
  have hpos := Nat.clog_pos (by decide : 1 < 2) ht
  have hl := Nat.pow_pred_clog_lt_self 2 ht
  calc
    _ = 2 ^ (Nat.clog 2 (2*d+1)-1+1) :=
      congrArg (2 ^ ·) (Nat.sub_add_cancel hpos).symm
    _ < 2 * (2*d+1) := by rw [pow_succ, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hl (by decide)

omit ok in
theorem pad_poly {d : ℕ → ℕ} (h : PolyBound d) :
    PolyBound (fun z ↦ 2 ^ Nat.clog 2 (2*d z+1)) := by
  obtain ⟨c,a,ha⟩ := (PolyBound.const 2).mul (((PolyBound.const 2).mul h).add (PolyBound.const 1))
  exact ⟨c,a,fun z hz ↦ (pad_bound (d z)).le.trans (ha z hz)⟩

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret Finset MeasureTheory Oracle.OneKey.Meter
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) {n : ℕ}

def generate (t : Bits (S.pairs z).length) : Batch.Pair (P z) := ((S.pairs z).run t).value

def reduce (g : Score (P z) n (bits z)) (x : Input (P z)) : ℝ :=
  𝔼 t : Bits (Nat.clog 2 (2*n+1)), padded (generate S z) (S.key z) g t x

theorem setup_gap (g : Score (P z) n (bits z)) :
    productLaw (generate S z) (S.key z) true g - productLaw (generate S z) (S.key z) false g =
      ((2 ^ Nat.clog 2 (2*n+1) : ℕ) : ℝ) *
       (external (generate S z) (S.key z) true (reduce S z g) -
        external (generate S z) (S.key z) false (reduce S z g)) :=
  padded_gap (generate S z) (S.K z) (S.pointwise z) (S.key z) g (Nat.le_pow_clog (by decide) _)

private theorem tape_expect {X : Type} (l b : ℕ)
    (f : ((Bits l × Bits l) × Bits b) → PMF X) (out : X) :
    let μ := ((uniform l).prod (uniform l)).prod (uniform b)
    (μ.toPMF.bind f out).toReal = 𝔼 p, (f p out).toReal := by
  intro μ
  have mass (p : (Bits l × Bits l) × Bits b) :
      (μ {p}).toReal = ((Fintype.card ((Bits l × Bits l) × Bits b) : ℝ))⁻¹ := by
    rcases p with ⟨⟨a,c⟩,y⟩
    dsimp only [μ]
    rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.prod_prod]
    simp [uniform_singleton, ENNReal.toReal_mul, mul_comm]
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    Fintype.expect_eq_sum_div_card]
  simp only [Measure.toPMF_apply, ENNReal.toReal_mul, mass, ← mul_sum, div_eq_inv_mul]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] [∀ z, MeasurableSingletonClass (P z).DK]

theorem original_law (E : PPT.KeyEncoding P) (mode : Bool) (test : PPT.Word → PMF Bool) :
    ((PPT.keyLaw S E mode z).bind test true).toReal =
      external (generate S z) (S.key z) mode (fun x ↦ (test (E z x) true).toReal) := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  let ν := ((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys
  let t := uniform (S.pairs z).length
  let μ := (t.prod t).prod (uniform (bits z))
  let gen := Prod.map (Prod.map (generate S z) (generate S z)) (S.key z).symm
  have dist : ν.toPMF = μ.toPMF.map gen := by
    rw [PMF.toPMF_eq_iff_toMeasure_eq, ← PMF.toMeasure_map _ _ (measurable_of_finite _),
      Measure.toPMF_toMeasure]
    dsimp only [ν, Setup.S, Setup.distribution]
    rw [Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
      Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _)]
    rfl
  change ((ν.toPMF.map (fun p ↦ E z (challenge mode p))).bind test true).toReal = _
  rw [dist, PMF.bind_map, PMF.bind_map]
  exact (tape_expect (S.pairs z).length (bits z)
    (fun p ↦ test (E z (challenge mode (gen p)))) true).trans (uniform_product _)

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret Finset MeasureTheory Oracle.OneKey.Meter
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open scoped BigOperators

variable {P : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup P bits) (H : ∀ z, Product.Payload (P z) (copies z) (bits z)) (z : ℕ)

def asScore (test : Input (Product.family S H z) → PMF Bool) :
    Score (P z) (copies z) (bits z) :=
  fun f a u ↦ (test ⟨f, a, u⟩ true).toReal

theorem family_law (mode : Bool) (test : Input (Product.family S H z) → PMF Bool) :
    external (generate (Product.setup S H) z) ((Product.setup S H).key z) mode
        (fun x ↦ (test x true).toReal) =
      productLaw (generate S z) (S.key z) mode (asScore S H z test) := by
  let split := Product.tapes (copies z) (S.pairs z).length
  refine Fintype.expect_equiv (split.prodCongr split) _ _ (fun p ↦ ?_)
  refine Fintype.expect_equiv (Product.blocks (copies z) (bits z)) _ _ (fun v ↦ ?_)
  cases mode <;> rfl

abbrev localWidth (n l : ℕ) := Product.headWidth n l

abbrev LocalTapes (n l b : ℕ) :=
  (Bits (localWidth n l) × Bits (localWidth n l)) × Bits (Product.width n b)

def slotInput (x : Input (P z)) (k : Slot (copies z))
    (p : LocalTapes (copies z) (S.pairs z).length (bits z)) : Input (Product.family S H z) :=
  let split := Product.tapes (copies z) (S.pairs z).length
  let r := (split p.1.1, split p.1.2)
  let u := Product.blocks (copies z) (bits z) p.2
  let f := Function.update (pub (generate S z) r.1) (edge k).2 x.focus
  let a := Function.update (pub (generate S z) r.2) (edge k).1 x.recipient
  let d := body (S.key z) a f k (fromLocal (generate S z) k r) u (S.key z x.tested)
  ⟨f, a, d⟩

def atSlot {X : Type} (test : Input (Product.family S H z) → PMF X) (x : Input (P z))
    (k : Slot (copies z)) : PMF X :=
  let l := Product.headWidth (copies z) (S.pairs z).length
  let b := Product.width (copies z) (bits z)
  let μ := ((uniform l).prod (uniform l)).prod (uniform b)
  μ.toPMF.bind fun p ↦ test (slotInput S H z x k p)

def trial {X : Type} (test : Input (Product.family S H z) → PMF X) (blank : PMF X)
    (x : Input (P z)) : PMF X :=
  let w := Nat.clog 2 (2*copies z+1)
  (uniform w).toPMF.bind fun t ↦
    if h : (rank w t).val < 2*copies z+1 then atSlot S H z test x ⟨(rank w t).val,h⟩
    else blank

theorem atSlot_value (test : Input (Product.family S H z) → PMF Bool) (x : Input (P z))
    (k : Slot (copies z)) :
    (atSlot S H z test x k true).toReal =
      single (generate S z) (S.key z) (asScore S H z test) k x := by
  unfold atSlot
  rw [tape_expect, uniform_product]
  let split := Product.tapes (copies z) (S.pairs z).length
  refine Fintype.expect_equiv (split.prodCongr split) _ _ (fun p ↦ ?_)
  exact Fintype.expect_equiv (Product.blocks (copies z) (bits z)) _ _ (fun _ ↦ rfl)

private theorem bits_expect {X : Type} (w : ℕ) (f : Bits w → PMF X) (out : X) :
    ((uniform w).toPMF.bind f out).toReal = 𝔼 t, (f t out).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    Fintype.expect_eq_sum_div_card, IdealSecret.card]
  simp only [Measure.toPMF_apply, ENNReal.toReal_mul, uniform_singleton, ← mul_sum,
    div_eq_inv_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]

theorem trial_value (test : Input (Product.family S H z) → PMF Bool) (blank : PMF Bool)
    (x : Input (P z)) :
    let w := Nat.clog 2 (2*copies z+1)
    (trial S H z test blank x true).toReal = reduce S z (asScore S H z test) x +
      𝔼 t : Bits w, if (rank w t).val < 2*copies z+1 then 0 else (blank true).toReal := by
  dsimp only [trial, reduce]
  rw [bits_expect, ← expect_add_distrib]
  refine expect_congr rfl fun t _ ↦ ?_
  by_cases h : (rank _ t).val < 2*copies z+1 <;> simp [padded, h, atSlot_value]

def channel (D : PPT.KeyEncoding (Product.family S H)) (x : Input (P z)) : PMF PPT.Word :=
  trial S H z (fun v ↦ PMF.pure (D z v)) (PMF.pure []) x

theorem channel_bind (D : PPT.KeyEncoding (Product.family S H)) (x : Input (P z))
    (test : PPT.Word → PMF Bool) :
    (channel S H z D x).bind test = trial S H z (test ∘ D z) (test []) x := by
  unfold channel trial
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext t
  split
  · simp only [atSlot, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
  · exact PMF.pure_bind _ _

theorem channel_diff (D : PPT.KeyEncoding (Product.family S H)) (x y : Input (P z))
    (test : PPT.Word → PMF Bool) :
    ((channel S H z D x).bind test true).toReal - ((channel S H z D y).bind test true).toReal =
      reduce S z (asScore S H z (test ∘ D z)) x - reduce S z (asScore S H z (test ∘ D z)) y := by
  rw [channel_bind, channel_bind, trial_value, trial_value, add_sub_add_right_eq_sub]

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open PPT.Frontier (frame)

def Implements (E : PPT.KeyEncoding P) (D : PPT.KeyEncoding (Product.family S H))
    (q : PPT.Word → PMF PPT.Word) : Prop :=
  ∀ mode s y, let x := draw (generate S z) (S.key z) mode s y
              q (E z x) = channel S H z D x

abbrev total (n l b : ℕ) :=
  Nat.clog 2 (2*n+1) + (localWidth n l + localWidth n l + Product.width n b)

def unroll (n l b : ℕ) :
    Bits (total n l b) ≃ Bits (Nat.clog 2 (2*n+1)) × LocalTapes n l b :=
  let a := localWidth n l
  let c := Product.width n b
  (Product.cut _ (a+a+c)).trans ((Equiv.refl _).prodCongr
    ((Product.cut (a+a) c).trans ((Product.cut a a).prodCongr (Equiv.refl _))))

def length (copies : ℕ → ℕ) (i : ℕ) := total (copies i) (S.pairs i).length (bits i)

def emit (D : PPT.KeyEncoding (Product.family S H)) (x : Input (P z))
    (t : Bits (length S copies z)) : PPT.Word :=
  let p := unroll (copies z) (S.pairs z).length (bits z) t
  if h : (rank _ p.1).val < 2*copies z+1 then
    D z (slotInput S H z x ⟨(rank _ p.1).val,h⟩ p.2)
  else []

theorem emit_law (D : PPT.KeyEncoding (Product.family S H)) (x : Input (P z)) :
    (uniform (length S copies z)).toPMF.map (emit S H z D x) = channel S H z D x := by
  let e := unroll (copies z) (S.pairs z).length (bits z)
  apply PMF.ext
  intro v
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  unfold channel trial
  rw [← PMF.bind_pure_comp, bits_expect, bits_expect]
  let g := fun p ↦ (PMF.pure (emit S H z D x (e.symm p)) v).toReal
  refine Eq.trans (Fintype.expect_equiv e _ g (fun t ↦ ?_)) ?_
  · dsimp only [g]
    rw [Equiv.symm_apply_apply]
    rfl
  rw [uniform_product]
  refine expect_congr rfl fun t _ ↦ ?_
  have h (p) : unroll (copies z) (S.pairs z).length (bits z) (e.symm (t,p)) = (t,p) :=
    e.apply_symm_apply _
  by_cases ht : (rank _ t).val < 2*copies z+1
  · simp only [g, emit, h, ht, dite_true, atSlot, tape_expect]
  · simp only [g, emit, h, ht, dite_false, Fintype.expect_const]

open ComputableInPolyTime in
theorem length_time {m q r : ℕ → ℕ} (size : PPT.Frontier.Sizes S m q r)
    (hc : ComputableInPolyTime copies encUnary encUnary) :
    ComputableInPolyTime (length S copies) encUnary encUnary := by
  have a := unary_add' size.pairs (unary_mul' hc size.pairs)
  have u := unary_mul' hc size.secret
  have c := unary_add' (unary_add' size.secret u) u
  have w := (unary_clog_const 2).comp (unary_add' (unary_mul' (.const 2) hc) (.const 1))
  exact unary_add' w (unary_add' (unary_add' a a) c)

abbrev Encoder := ((ℕ × PPT.Word) × PPT.Word) → PPT.Word

def seeded (copies : ℕ → ℕ) (code : Encoder) (i : ℕ) (v : PPT.Word) : ProbComp PPT.Word :=
  (fun t ↦ code ((i,v),t)) <$> BitString.sampleList (length S copies i)

theorem seeded_time (code : Encoder)
    (hlen : ComputableInPolyTime (length S copies) encUnary encUnary)
    (time : ComputableInPolyTime code (encProd (encProd encUnary encBits) encBits) encBits) :
    IsPPT encBits (seeded S copies code) := by
  have count : ComputableInPolyTime (fun x ↦ length S copies x.1) (encProd encUnary encBits)
      encUnary := hlen.comp (by fun_prop)
  exact IsPPTOn.of_seeded count time

def Correct (E : PPT.KeyEncoding P) (D : PPT.KeyEncoding (Product.family S H))
    (code : Encoder) : Prop :=
  ∀ i mode s y t, let x := draw (generate S i) (S.key i) mode s y
                  code ((i,E i x), List.ofFn t) = emit S H i D x t

theorem seeded_value (E : PPT.KeyEncoding P) (D : PPT.KeyEncoding (Product.family S H))
    (code : Encoder) (ok : Correct S H E D code) :
    Implements S H z E D (fun v ↦ ProbComp.eval (seeded S copies code z v)) := by
  intro mode s y
  dsimp only [seeded]
  rw [ProbComp.eval_map, BitString.eval_sampleList, ← PPT.Frontier.toss_eq, PPT.toss, PMF.map_comp,
    ← emit_law]
  exact congrArg (fun f ↦ PMF.map f _) (funext fun t ↦ ok z mode s y t)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] [∀ z, MeasurableSingletonClass (P z).DK]

theorem pmf_gap (E : PPT.KeyEncoding P) (D : PPT.KeyEncoding (Product.family S H))
    (q : PPT.Word → PMF PPT.Word) (ok : Implements S H z E D q) (test : PPT.Word → PMF Bool) :
    let product := PPT.keyLaw (Product.setup S H) D
    let one := fun mode ↦ (PPT.keyLaw S E mode z).bind q
    ((product true z).bind test true).toReal - ((product false z).bind test true).toReal =
      ((2 ^ Nat.clog 2 (2*copies z+1) : ℕ) : ℝ) *
       (((one true).bind test true).toReal - ((one false).bind test true).toReal) := by
  dsimp only
  rw [original_law, original_law, family_law S H z true (fun x ↦ test (D z x)),
    family_law S H z false (fun x ↦ test (D z x)), setup_gap, PMF.bind_bind, PMF.bind_bind,
    original_law, original_law]
  congr 1
  unfold external
  simp_rw [← expect_sub_distrib]
  refine expect_congr rfl fun s _ ↦ expect_congr rfl fun y _ ↦ ?_
  rw [ok true s y, ok false s y]
  exact (channel_diff S H z D _ _ test).symm

theorem transfer_hkr (W : PPT.Wire P) (V : PPT.Wire (Product.family S H))
    (poly : PolyBound copies) (secure : PPT.Frontier.HKR S W)
    (code : ℕ → PPT.Word → ProbComp PPT.Word) (time : IsPPT encBits code)
    (value : ∀ z, Implements S H z (PPT.Wire.keyInput S W frame)
      (PPT.Wire.keyInput (Product.setup S H) V frame) (fun x ↦ ProbComp.eval (code z x))) :
    PPT.Frontier.HKR (Product.setup S H) V := by
  let E := PPT.Wire.keyInput S W frame
  let D := PPT.Wire.keyInput (Product.setup S H) V frame
  let q := fun z x ↦ ProbComp.eval (code z x)
  have one : ComputationallyIndistinguishable
      (fun z ↦ (PPT.keyLaw S E true z).bind (q z))
      (fun z ↦ (PPT.keyLaw S E false z).bind (q z)) :=
    ComputationallyIndistinguishable.bind secure time
  apply computationallyIndistinguishable_iff_tests.mpr
  intro test fast
  have small := PPT.game_small
    (g := fun mode z ↦ ((PPT.keyLaw S E mode z).bind (q z)).bind (test z))
    (computationallyIndistinguishable_iff_tests.mp one test fast)
  apply (PPT.game_iff (fun mode z ↦
    (PPT.keyLaw (Product.setup S H) D mode z).bind (test z))).mpr
  refine (small.mul_poly (pad_poly poly)).mono fun i ↦ ?_
  have hp : 0 ≤ ((2 ^ Nat.clog 2 (2*copies i+1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [pmf_gap S H i E D (q i) (value i), abs_mul, abs_of_nonneg hp, ENNReal.ofReal_mul hp,
    ENNReal.ofReal_natCast]

theorem hkr_of_encoder {m q r : ℕ → ℕ} (size : PPT.Frontier.Sizes S m q r)
    (hc : ComputableInPolyTime copies encUnary encUnary)
    (W : PPT.Wire P) (V : PPT.Wire (Product.family S H)) (secure : PPT.Frontier.HKR S W)
    (code : Encoder)
    (time : ComputableInPolyTime code (encProd (encProd encUnary encBits) encBits) encBits)
    (ok : Correct S H (PPT.Wire.keyInput S W frame)
      (PPT.Wire.keyInput (Product.setup S H) V frame) code) :
    PPT.Frontier.HKR (Product.setup S H) V :=
  transfer_hkr S H W V (PPT.Frontier.bounded hc) secure (seeded S copies code)
    (seeded_time S code (length_time S size hc) time)
    (fun i ↦ seeded_value S H i _ _ code ok)

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret Oracle.OneKey.Meter
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM
open PPT (Word)
open PPT.Frontier (frame unpair unpair_frame)

def readBits (b : ℕ) (w : Word) : Bits b := fun i ↦ w[i.val]?.getD false

theorem readBits_ofFn {b : ℕ} (t : Bits b) : readBits b (List.ofFn t) = t := by
  funext i
  simp [readBits, i.isLt]

def array {n : ℕ} (v : Addresses n → Word) : Word :=
  encList encBits (List.ofFn fun i ↦ v (finSuccEquiv n i))

def wordSlot (C : PPT.Local) (z n l b : ℕ) (w : Word) (k : Slot n) (p : LocalTapes n l b) :
    Word :=
  let q := unpair w
  let ab := unpair q.1
  let split := Product.tapes n l
  let foc := fun j ↦ C.pair (z, List.ofFn (split p.1.1 j))
  let recp := fun i ↦ C.pair (z, List.ofFn (split p.1.2 i))
  let f := Function.update (fun j ↦ (foc j).1) (edge k).2 ab.1
  let a := Function.update (fun i ↦ (recp i).1) (edge k).1 ab.2
  let t := fun i j ↦
    if i = (edge k).1 then
      if j = (edge k).2 then readBits b q.2
      else readBits b (C.share (z, a i, (foc j).2))
    else readBits b (C.share (z, f j, (recp i).2))
  let block := prior k.val (Product.blocks n b p.2) t
  frame (frame (array f, array a), List.ofFn ((Product.blocks n b).symm block))

variable {P : ℕ → Suite} {bits copies : ℕ → ℕ} {S : Setup P bits}
    {W : PPT.Wire P} {C : PPT.Local}
    (H : ∀ z, Product.Payload (P z) (copies z) (bits z))

theorem encoded_update {X : Type} {n : ℕ} (e : X ↪ Word) (v : Addresses n → X)
    (i : Addresses n) (x : X) :
    Function.update (fun j ↦ e (v j)) i (e x) =
      fun j ↦ e (Function.update v i x j) := by
  funext j
  by_cases h : j = i
  · simp [h]
  · simp [Function.update_of_ne h]

theorem wordSlot_value (hp : PPT.PairCorrect S W C) (hs : PPT.ShareCorrect S W C)
    (z : ℕ) (x : Input (P z)) (k : Slot (copies z))
    (p : LocalTapes (copies z) (S.pairs z).length (bits z)) :
    wordSlot C z (copies z) (S.pairs z).length (bits z) (PPT.Wire.keyInput S W frame z x) k p =
      PPT.Wire.keyInput (Product.setup S H) (Product.wire S H W) frame z
        (slotInput S H z x k p) := by
  simp only [wordSlot, PPT.Wire.keyInput, unpair_frame, hp z, encoded_update, hs z,
    readBits_ofFn]
  rfl

def encode (C : PPT.Local) (copies l bits : ℕ → ℕ) : Encoder := fun r ↦
  let z := r.1.1
  let n := copies z
  let p := unroll n (l z) (bits z) (readBits _ r.2)
  if h : (rank _ p.1).val < 2*n+1 then
    wordSlot C z n (l z) (bits z) r.1.2 ⟨(rank _ p.1).val,h⟩ p.2
  else []

theorem encode_value (hp : PPT.PairCorrect S W C) (hs : PPT.ShareCorrect S W C) :
    Correct S H (PPT.Wire.keyInput S W frame)
      (PPT.Wire.keyInput (Product.setup S H) (Product.wire S H W) frame)
      (encode C copies (fun z ↦ (S.pairs z).length) bits) := by
  intro z mode s y t
  have ht : readBits (total (copies z) (S.pairs z).length (bits z)) (List.ofFn t) = t :=
    readBits_ofFn t
  simp only [encode, ht, emit, wordSlot_value H hp hs]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] [∀ z, MeasurableSingletonClass (P z).DK]

theorem hkr {m q r : ℕ → ℕ} (p : PPT.Frontier.Inputs S W m q r)
    (hc : ComputableInPolyTime copies encUnary encUnary)
    (secure : PPT.Frontier.HKR S W)
    (time : ComputableInPolyTime (encode p.program copies (fun z ↦ (S.pairs z).length) bits)
      (encProd (encProd encUnary encBits) encBits) encBits) :
    PPT.Frontier.HKR (Product.setup S H) (Product.wire S H W) :=
  hkr_of_encoder S H p.size hc W (Product.wire S H W) secure _ time
    (encode_value H p.good.keys p.good.share)

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

end
