import Proofs.BeeKEM.PPT.Scalar.Bound
import Scratch.BeeKEMPPT.ConditionalHKR

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace

open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Levels.Family
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 580000

variable {P : ℕ → Suite} {bits m q r h D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {τ : ℕ → Type}

abbrev Seed (S : Setup P bits) (z : ℕ) := Bits (S.pairs z).length

def arm (S : Setup P bits) (W : Wire P) (D N q : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) (ω : Word) (x b y : Seed S z)
    (t : Bits (tapeLength S D N z)) (v : Bits (bits z)) : ℝ :=
  let a := ((S.pairs z).run x).value
  let label := ((S.pairs z).run y).value.1
  let packet := row (Record.Machine.source S z (D z) (N z) t) ((S.pairs z).run b).value.2
  let key := (S.key z) ((P z).share label a.2)
  let f := fun (i : Wide.Slot (q z)) (u : Bits (bits z)) =>
    Projection.score (A k i.val) z (D z) (N z) ω
      (W.pk z label,W.pk z a.1,Record.Machine.write S W z packet,List.ofFn u)
  ∑ i, Indexed.diff (f i key, f i v)

def diagonal (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) : ℝ :=
  𝔼 ω : Bits (L z), 𝔼 x, 𝔼 y, 𝔼 t, 𝔼 v, arm S W D N q A z k (List.ofFn ω) x x y t v

theorem diagonal_eq (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z) (z k : ℕ) :
    diagonal S W D N q L A z k = Indexed.total S W D N q L A hd z k := by
  unfold diagonal arm Indexed.total
  simp only [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold Projection.mean
  refine expect_congr rfl fun ω _ => ?_
  refine Eq.trans ?_ (Indexed.reference_law p D N (A k i.val) z (hd z) (List.ofFn ω))
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ =>
    expect_congr rfl fun t _ => expect_congr rfl fun v _ => ?_
  rw [Indexed.reference_value p D N _ z (hd z)]
  simp only [Indexed.diff, Indexed.value, Projection.score_write S W _ z _ (hd z)]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

abbrev actual (S : Setup P bits) (W : Wire P) (m q r : ℕ → ℕ)
    (A : Indexed.Family TrialRun.Memory) :=
  diagonal S W (Varying.height q) (Scalar.poolSize m q) q
    (TrialTape.length S m q (Varying.height q) r) A

theorem program (p : Inputs S W m q r) (err : Negligible S.honestError)
    (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      (∀ z k, 1 ≤ k → totalFlex hh S T z k = actual S W m q r A z (clipped q z k)) ∧
      (PPT.WindowSmall q (fun z k => |actual S W m q r A z k|) → FlexSecure hh S T) := by
  intro T
  obtain ⟨A,fast,exactly⟩ := TrialRun.stages p
    (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r)
  have eq (z k : ℕ) (hk : 1 ≤ k) :
      totalFlex hh S T z k = actual S W m q r A z (clipped q z k) := by
    rw [flex_total_height hh (Varying.positive q) S room (fun _ => Nat.le_succ _) T,
      Disclosure.flex_capped (Varying.positive q) S T z k, actual,
      diagonal_eq p _ _ _ _ (fun z _ => Varying.positive q z)]
    exact Scalar.at_window (Varying.positive q) S W T A z (clipped q z k)
      (exactly.sim z _ (clipped_pos q z hk) (clipped_le q z k))
  refine ⟨A,fast,exactly,eq,?_⟩
  rintro ⟨ε,hε,small⟩
  have : ∀ z, Countable (P z).SK := fun z => (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z => (S.key z).injective.countable
  rw [HeightGuard.iff_ki room err p, Phase.Private.flex_eq]
  refine ⟨_,hε,fun z k hk => ?_⟩
  simp only [Residual.magnitude, eq z k hk]
  exact ENNReal.ofReal_le_ofReal (small z _ (clipped_pos q z hk) (clipped_le q z k))

#print axioms program

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
end

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open scoped BigOperators NNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

def width (S : Setup P bits) (D N q L : ℕ → ℕ) (z : ℕ) :=
  L z + ((S.pairs z).length + (tapeLength S D N z + (Indexed.digits (q z) + Indexed.digits (q z))))

def feed (p : Inputs S W m q r) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z : ℕ) (w : Word) (v : Word × Word × Word × Word) :=
  let digits := Indexed.digits (q z)
  let k := Indexed.window (q z) (v.2.2.2.take digits)
  let i := Indexed.slot (q z) (v.2.2.2.drop digits)
  let key := p.program.pair (z,v.2.1)
  let record := Record.Machine.run S p.program D N (z,key.2,v.2.2.1)
  Projection.score (A k i) z (D z) (N z) v.1
    (Fields.right (Fields.left w), Fields.left (Fields.left w), record, Fields.right w)

def reader (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ) :
    PPT.Reader := fun x =>
  let z := x.1.1
  feed p D N A z x.1.2 (Indexed.segments (L z) (S.pairs z).length (tapeLength S D N z) x.2)

theorem width_time (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (width S D N q L) encUnary encUnary := by
  have w := Indexed.digits_time p.size.queries
  exact unary_add' hL (unary_add' p.size.pairs
    (unary_add' (Record.Machine.hl p hD hN) (unary_add' w w)))

theorem reader_time (p : Inputs S W m q r) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ConditionalHKR.Fast (reader p D N L A) := by
  let e := encProd (encProd encUnary encBits) encBits
  have inp : ComputableInPolyTime (@id ((ℕ × Word) × Word)) e e := id'
  have z := inp.fst'.fst'
  have w := inp.fst'.snd'
  have bound := p.size.queries.comp z
  have digs := Indexed.digits_time bound
  have v := Indexed.segments_time (hL.comp z) (p.size.pairs.comp z)
    ((Record.Machine.hl p hD hN).comp z) inp.snd'
  have idx := v.snd'.snd'.snd'
  have k := unary_add' (binary_min_unary' (unary_add' bound (.const 1))
    (bitsToNat.comp (take_time idx digs))) (.const 1)
  have i := binary_min_unary' bound (bitsToNat.comp (Product.Machine.skip_time idx digs))
  have key := p.good.time.pair.comp (z.prod v.snd'.fst')
  have packet := (Record.Machine.time p hD hN).comp (z.prod (key.snd'.prod v.snd'.snd'.fst'))
  exact Indexed.score_time ht (k.prod i) z (hD.comp z) (hN.comp z) v.fst'
    (Fields.right_time (Fields.left_time w)) (Fields.left_time (Fields.left_time w))
    packet (Fields.right_time w)

theorem retry (n : ℕ) (f : Fin (2^n) → ℝ) :
    Lottery.Retry.mean f = 𝔼 t : Bits n, f (rank n t) := by
  rw [show Lottery.Retry.mean f = 𝔼 i, f i from by
    rw [Lottery.Retry.mean, Fintype.expect_eq_sum_div_card,Fintype.card_fin]]
  exact (Fintype.expect_equiv (rank n) _ _ (fun _ => rfl)).symm

def entry (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Indexed.Family σ)
    (z : ℕ) (ω : Word) (x b : Seed S z) (t : Bits (tapeLength S D N z))
    (k i : ℕ) : ℝ :=
  let a := ((S.pairs z).run x).value
  let packet := row (Record.Machine.source S z (D z) (N z) t) ((S.pairs z).run b).value.2
  𝔼 y : Seed S z, 𝔼 v : Bits (bits z),
    let label := ((S.pairs z).run y).value.1
    let key := (S.key z) ((P z).share label a.2)
    let f := fun u : Bits (bits z) =>
      Projection.score (A k i) z (D z) (N z) ω
        (W.pk z label,W.pk z a.1,Record.Machine.write S W z packet,List.ofFn u)
    Indexed.diff (f key, f v)

theorem expand (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ) (z : ℕ) :
    ConditionalHKR.energy S W (width S D N q L) (reader p D N L A) z =
    𝔼 x, 𝔼 ω : Bits (L z), 𝔼 b, 𝔼 t,
      𝔼 a : Bits (Indexed.digits (q z)), 𝔼 c : Bits (Indexed.digits (q z)),
      (entry S W D N A z (List.ofFn ω) x b t
        (Indexed.window (q z) (List.ofFn a)) (Indexed.slot (q z) (List.ofFn c)))^2 := by
  unfold ConditionalHKR.energy
  rw [retry]
  refine expect_congr rfl fun x _ => ?_
  rw [retry]
  let g := fun s =>
    (ConditionalHKR.gap S W (fun u => feed p D N A u.1.1 u.1.2 s) z (rank _ x) [])^2
  refine Eq.trans ?_ ((Indexed.four (L z) (S.pairs z).length (tapeLength S D N z)
    (Indexed.digits (q z) + Indexed.digits (q z)) g).trans ?_)
  · refine expect_congr rfl fun a _ => ?_
    simp only [ConditionalHKR.tape, Equiv.symm_apply_apply]
    rfl
  refine expect_congr rfl fun ω _ => expect_congr rfl fun b _ => expect_congr rfl fun t _ => ?_
  let h := fun a c : Word =>
    (entry S W D N A z (List.ofFn ω) x b t (Indexed.window (q z) a) (Indexed.slot (q z) c))^2
  refine Eq.trans ?_ (Indexed.two _ _ h)
  refine expect_congr rfl fun v _ => ?_
  dsimp only [g, h, ConditionalHKR.gap, entry]
  congr 1
  rw [retry, retry _ (fun j => Lottery.Retry.mean fun k => Tally.point
    (ConditionalHKR.trial S W _ z (rank _ x) [] false j k)), ← expect_sub_distrib]
  refine expect_congr rfl fun y _ => ?_
  rw [retry, retry, ← expect_sub_distrib]
  refine expect_congr rfl fun u _ => ?_
  have eq : (P z).share ((S.pairs z).run x).value.1 ((S.pairs z).run y).value.2 =
      (P z).share ((S.pairs z).run y).value.1 ((S.pairs z).run x).value.2 := by
    rw [← S.pointwise z x, ← S.pointwise z y, (S.K z).symmetry]
  simp only [ConditionalHKR.trial, Copies.pairAt, ConditionalHKR.tape, Equiv.symm_apply_apply,
    feed, Fields.left_pair, Fields.right_pair, p.good.keys z b, Record.Machine.ok p D N z _ t,
    Tally.point, Indexed.diff, Indexed.value, eq]
  rfl

def mixed (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) : ℝ :=
  𝔼 x, 𝔼 ω : Bits (L z), 𝔼 b, 𝔼 t,
    (𝔼 y, 𝔼 v, arm S W D N q A z k (List.ofFn ω) x b y t v)^2

theorem mixed_le (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Indexed.Family σ) (z k : ℕ)
    (hk : 1 ≤ k) (up : k ≤ q z + 2) :
    mixed S W D N q L A z k ≤ ((q z + 1 : ℕ) : ℝ) * ((Indexed.count (q z) : ℝ) *
      ConditionalHKR.energy S W (width S D N q L) (reader p D N L A) z) := by
  rw [expand p D N L A z]
  unfold mixed
  simp only [mul_expect]
  refine expect_le_expect fun x _ => expect_le_expect fun ω _ =>
    expect_le_expect fun b _ => expect_le_expect fun t _ => ?_
  simp only [arm,expect_sum_comm]
  simpa only [entry,mul_expect] using Scalar.row_loss (q z) k hk up (entry S W D N A z (List.ofFn ω) x b t)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem mixed_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k, 1 ≤ k → k ≤ q z+2 → mixed S W D N q L A z k ≤ ε z := by
  obtain ⟨δ,small,law⟩ := ConditionalHKR.conditional_square p hk
    (width_time p hD hN hL) (reader_time p ht hD hN hL)
  have poly := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  refine ⟨_, (small.polynomiallyBounded_mul
    (Indexed.count_poly p.size.queries)).polynomiallyBounded_mul poly,?_⟩
  intro z k pos up
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast, law]
  exact mixed_le p D N L A z k pos up

#print axioms mixed_small

theorem slot_small (p : Inputs S W m q r) (hk : HKR S W) (ht : Indexed.Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k i, 1 ≤ k → k ≤ q z+2 → i ≤ q z →
        (𝔼 x, 𝔼 ω : Bits (L z), 𝔼 b, 𝔼 t, (entry S W D N A z (List.ofFn ω) x b t k i)^2) ≤ ε z := by
  obtain ⟨δ,small,law⟩ := ConditionalHKR.conditional_square p hk
    (width_time p hD hN hL) (reader_time p ht hD hN hL)
  refine ⟨_, small.polynomiallyBounded_mul (Indexed.count_poly p.size.queries),?_⟩
  intro z k i pos up hi
  rw [NNReal.coe_mul, NNReal.coe_natCast, law, expand p D N L A z]
  simp only [mul_expect]
  refine expect_le_expect fun x _ => expect_le_expect fun ω _ =>
    expect_le_expect fun b _ => expect_le_expect fun t _ => ?_
  simpa only [mul_expect] using
    Indexed.entry (q z) (entry S W D N A z (List.ofFn ω) x b t) pos up hi

#print axioms slot_small

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Levels.Family
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {P : ℕ → Suite} {bits m q r h D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {A : Indexed.Family σ}

abbrev Weights (S : Setup P bits) (D N L : ℕ → ℕ) :=
  ∀ z : ℕ, ℕ → Seed S z → Bits (L z) → Seed S z → Bits (tapeLength S D N z) → ℝ

def avg (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (z k : ℕ) (x : Seed S z) (ω : Bits (L z)) (b : Seed S z)
    (t : Bits (tapeLength S D N z)) : ℝ :=
  𝔼 y, 𝔼 v, arm S W D N q A z k (List.ofFn ω) x b y t v

def remainder (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (w : Weights S D N L) (z k : ℕ) : ℝ :=
  𝔼 x, 𝔼 ω, 𝔼 b, 𝔼 t, (avg S W D N q L A z k x ω x t -
    w z k x ω b t * avg S W D N q L A z k x ω b t)

theorem sub_eq (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (w : Weights S D N L) (z k : ℕ) :
    diagonal S W D N q L A z k - remainder S W D N q L A w z k =
      𝔼 x, 𝔼 ω, 𝔼 b, 𝔼 t, w z k x ω b t * avg S W D N q L A z k x ω b t := by
  rw [remainder]
  simp only [expect_sub_distrib, Fintype.expect_const]
  suffices diagonal S W D N q L A z k = 𝔼 x, 𝔼 ω, 𝔼 t, avg S W D N q L A z k x ω x t by
    rw [this, sub_sub_cancel]
  rw [diagonal, expect_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun ω _ => ?_
  simp only [avg]
  rw [expect_comm]

theorem mean_sq {X : Type} [Fintype X] [Nonempty X] (g : X → ℝ) :
    (𝔼 x, g x)^2 ≤ 𝔼 x, (g x)^2 := by
  simpa only [mul_one, one_pow, Fintype.expect_const] using
    (expect_mul_sq_le_sq_mul_sq univ g (fun _ => 1))

theorem rem_sq (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Indexed.Family σ)
    (w : Weights S D N L) (z k : ℕ) (B : ℕ)
    (limit : ∀ x ω b t, |w z k x ω b t| ≤ B) :
    (diagonal S W D N q L A z k - remainder S W D N q L A w z k)^2 ≤
      (B : ℝ)^2 * mixed S W D N q L A z k := by
  rw [sub_eq, mixed]
  simp only [mul_expect]
  refine (mean_sq _).trans (expect_le_expect fun x _ =>
    (mean_sq _).trans (expect_le_expect fun ω _ =>
      (mean_sq _).trans (expect_le_expect fun b _ =>
        (mean_sq _).trans (expect_le_expect fun t _ => ?_))))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (limit x ω b t) 2

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem residual_program (p : Inputs S W m q r) (hk : HKR S W) (err : Negligible S.honestError)
    (hh : ∀ z, 0 < h z) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Fields.Machine.tagged a (channel S W m) W q r
    let d := Varying.height q
    let n := Scalar.poolSize m q
    let l := TrialTape.length S m q d r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      ∀ (w : Weights S d n l) (B : ℕ → ℕ), PolynomiallyBounded B →
      (∀ z k x ω b t, |w z k x ω b t| ≤ B z) →
      (∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
        ∀ z k, 1 ≤ k → k ≤ q z+2 → |remainder S W d n q l A w z k| ≤ ε z) →
      FlexSecure hh S T := by
  intro T d n l
  obtain ⟨A,fast,valid,_,close⟩ := program p err hh room a
  refine ⟨A,fast,valid,?_⟩
  intro w B poly limit small
  obtain ⟨ε,hε,control⟩ := small
  have hd := p.size.height
  have hn := TrialTape.count_time p hd
  have hl := TrialTape.length_time p hd
  obtain ⟨δ,hδ,law⟩ := mixed_small p hk fast hd hn hl
  have good := hε.add ((hδ.sqrt).polynomiallyBounded_mul poly)
  apply close
  have goodreal := (PPT.negligible_iff _).mp good
  refine ⟨fun z => ((ε z + (B z : ℝ≥0)*NNReal.sqrt (δ z) : ℝ≥0) : ℝ),?_,?_⟩
  · simpa only [Pi.add_apply, ENNReal.coe_nnreal_eq] using goodreal
  intro z k pos up
  let y := actual S W m q r A z k
  let R := remainder S W d n q l A w z k
  have e : |y - R| ≤ ((B z : ℝ≥0) * NNReal.sqrt (δ z) : ℝ≥0) := by
    rw [← Real.norm_eq_abs]
    rw [← coe_nnNorm, NNReal.coe_le_coe, ← NNReal.sqrt_sq (B z), ← NNReal.sqrt_mul]
    apply NNReal.le_sqrt_iff_sq_le.mpr
    rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      coe_nnNorm, Real.norm_eq_abs, sq_abs]
    exact (rem_sq S W d n q l A w z k (B z) (limit z k)).trans
      (mul_le_mul_of_nonneg_left (law z k pos up) (sq_nonneg _))
  change |y| ≤ ((ε z + (B z : ℝ≥0) * NNReal.sqrt (δ z) : ℝ≥0) : ℝ)
  rw [NNReal.coe_add]
  exact (show |y| ≤ |R| + |y-R| by rw [_root_.add_comm]; simpa only [sub_add_cancel] using abs_add_le (y-R) R).trans
    (add_le_add (control z k pos up) e)

#print axioms residual_program
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {D N : ℕ} {σ : Type}

theorem top_contact (S : Setup P bits) (W : Wire P) (A : Projection.Stages σ)
    (z : ℕ) (ω : Word) (hd : 0 < N → 0 < D) (label pub : (P z).PK)
    (s : ScalarTransfer.Seed (P z) D N) (x b : (P z).SK) (v : Bits (bits z))
    (change : Projection.score A z D N ω
       (W.pk z label,W.pk z pub,Record.Machine.write S W z (row s x),List.ofFn v) ≠
      Projection.score A z D N ω
       (W.pk z label,W.pk z pub,Record.Machine.write S W z (row s b),List.ofFn v)) :
    let choice := ((Projection.model S W A z D N ω hd).plan label s.old).2
    ∃ i, (choice i).val + 1 = D ∧
      (row s x).cells (choice i) i ≠ (row s b).cells (choice i) i := by
  intro choice
  by_contra bad
  have cells : (fun i => (row s x).cells (choice i) i) =
      (fun i => (row s b).cells (choice i) i) := by
    funext i
    by_cases top : (choice i).val + 1 = D
    · exact not_not.mp fun ne => bad ⟨i,top,ne⟩
    · have small : (choice i).val + 1 < D := lt_of_le_of_ne (choice i).isLt top
      simp only [row,small,↓reduceDIte]
  let B := Projection.model S W A z D N ω hd
  have same : project B label pub (row s x) v = project B label pub (row s b) v := by
    exact congrArg (fun f => B.run (B.plan label s.old).1 (fun j => (s.focus j).1) pub f v) cells
  unfold B at same
  rw [← Projection.score_write, ← Projection.score_write] at same
  apply change
  exact IndexedValueInjective _ _ same
where
  IndexedValueInjective (u v : Bool) (e : (if u then 1 else 0 : ℝ) = (if v then 1 else 0 : ℝ)) :
      u = v := by
    cases u <;> cases v <;> simp_all only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero]

#print axioms top_contact
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace
end
