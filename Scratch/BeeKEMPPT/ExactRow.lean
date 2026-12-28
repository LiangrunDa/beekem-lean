import Scratch.BeeKEMPPT.FixedPair
import Scratch.BeeKEMPPT.Research.fresh_probability.RowMean
import Proofs.BeeKEM.PPT.Frontier.GaugeEnergy

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret Live Live.Wide Live.Wide.Select Phase.Private Phase.Private.Window
open PPT PPT.Frontier PPT.Frontier.Fields Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open scoped BigOperators NNReal ENNReal

open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Levels.Family

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem row_energy (q : ℕ → ℕ) (X : Residual.Amount) (z : ℕ) :
    (Gauge.span q z : ℝ)^2 * (𝔼 x : Bits (Indexed.digits (q z)),
       (X z (Indexed.window (q z) (List.ofFn x)) / (2 ^ Indexed.digits (q z) : ℝ)) ^ 2) =
    Gauge.energy q X z := by
  have span : (Gauge.span q z : ℝ) = 2 ^ Indexed.digits (q z) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
    rfl
  rw [span, mul_expect]
  let g := fun i : Fin (Gauge.span q z) => X z (Gauge.index q z i.val) ^ 2
  have avg : Gauge.energy q X z = 𝔼 i, g i := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    rfl
  rw [avg]
  refine Fintype.expect_equiv (rank (Indexed.digits (q z))) _ _ fun x => ?_
  have he : Indexed.window (q z) (List.ofFn x) =
      Gauge.index q z (rank (Indexed.digits (q z)) x).val := by
    rw [Indexed.window, rank_word, Gauge.index, clipped, Phase.cap]
    omega
  rw [he, ← mul_pow, mul_div_cancel₀ _ (by positivity)]

theorem row_small_iff (pq : PolyBound q) (X : Residual.Amount) (e : ℕ → ℝ)
    (nonneg : ∀ z, 0 ≤ e z)
    (law : ∀ z, (Gauge.span q z : ℝ)^2 * e z = Gauge.energy q X z) :
    Cslib.Crypto.Negligible (fun z => ‖e z‖₊) ↔
    UniformSmall (Residual.magnitude (Levels.Family.cut q X)) := by
  rw [PPT.negligible_iff, ← Gauge.energy_iff pq]
  have mult (z : ℕ) : ENNReal.ofReal (Gauge.energy q X z) =
      ↑(Gauge.span q z ^ 2 : ℕ) * (‖e z‖₊ : ℝ≥0∞) := by
    rw [← law z, ← Nat.cast_pow, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (nonneg z)]
  simp only [mult]
  constructor
  · have growth := Gauge.span_poly pq
    exact fun small => small.mul_poly (show PolyBound (fun z => Gauge.span q z ^ 2) by
      simp only [pow_two]
      exact growth.mul growth)
  intro small
  refine small.mono fun z => le_mul_of_one_le_left zero_le ?_
  have pos := Gauge.span_pos q z
  exact_mod_cast one_le_pow₀ pos

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem exact_program (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (a : Machine.Program) :
    let T := Machine.tagged a (channel S W m) W q r
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W (Varying.height q) (poolSize m q) copies
      let S' := setup S H
      let W' := wire S H W
      let pp := inputs p (Record.Machine.program p p.size.height
        (TrialTape.count_time p p.size.height) hn) hn
      ∃ (_ : Boxes pp) (Z : Test → Bool) (u : ℕ → ℕ),
        Time Z ∧ ComputableInPolyTime u encUnary encUnary ∧
        HKR S' W' ∧ SingleCPA S' W' ∧ Negligible S'.honestError ∧
        (∀ z ω a f, fixedRaw S' W' Z z ω a f = raw S' W' Z z ω) ∧
        (∀ z a f, fixedMean S' W' Z u z a f = mean S' W' Z u z) ∧
        (∀ z, 0 ≤ mean S' W' Z u z) ∧
        (∀ z, (Gauge.span q z : ℝ)^2 * mean S' W' Z u z =
          Gauge.energy q (totalFlex hh S T) z) ∧
        (Cslib.Crypto.Negligible (fun z => ‖mean S' W' Z u z‖₊) ↔ FlexSecure hh S T) := by
  intro T
  obtain ⟨A,hA,_,eq,_⟩ := TrialTrace.program p err hh room a
  let D := Varying.height q
  let N := poolSize m q
  let L := TrialTape.length S m q D r
  let hd : ∀ z, 0 < N z → 0 < D z := fun z _ => Varying.positive q z
  have hD : ComputableInPolyTime D encUnary encUnary := p.size.height
  have hN := TrialTape.count_time p hD
  have hL := TrialTape.length_time p hD
  let R := TrialTrace.RowMean.length q L
  let F := TrialTrace.RowMean.family q A
  have hR := TrialTrace.RowMean.length_time p.size.queries hL
  have hF := TrialTrace.RowMean.time hA p.size.queries
  have hu := Indexed.size_time p hD hN hR
  have hB := Indexed.calibrate_time p hF hD hN hR
  obtain ⟨n,hn,box,space,hk',se',err'⟩ := qualify p hk se err hD hN
  let H := Record.Machine.bundle S W D N n
  let pp := inputs p (Record.Machine.program p hD hN hn) hn
  let B := Indexed.calibrate p D N R F
  let Z := lifted pp.program bits D N n B
  let u := Indexed.size S D N q R
  have ht : Time Z := lifted_time pp.good.time p.size.secret hD hN hn hB
  have raw_eq (z : ℕ) (ω : Word) : raw (setup S H) (wire S H W) Z z ω =
      Projection.gap S W D N B z ω (hd z) :=
    raw_lift S W pp.program pp.good.share z (space z) (hd z) B ω
  have fixed (z : ℕ) (ω : Word) (x y : Public (P z) (n z)) :
      fixedRaw (setup S H) (wire S H W) Z z ω x y = raw (setup S H) (wire S H W) Z z ω :=
    (fixed_lift S W pp.program pp.good.share z (space z) (hd z) B ω x y).trans (raw_eq z ω).symm
  have law (z : ℕ) : mean (setup S H) (wire S H W) Z u z =
      Projection.mean S W D N (Indexed.calibrate p D N R F) (Indexed.size S D N q R) z (hd z) :=
    Finset.expect_congr rfl fun i _ => raw_eq z (List.ofFn i)
  let E := mean (setup S H) (wire S H W) Z u
  have energy (z : ℕ) : (Gauge.span q z : ℝ) ^ 2 * E z =
      Gauge.energy q (totalFlex hh S T) z := by
    rw [show E z = _ from law z, TrialTrace.RowMean.square p D N L A z,
      ← row_energy]
    refine congrArg (_ * ·) (expect_congr rfl fun x _ => ?_)
    let k := Indexed.window (q z) (List.ofFn x)
    have pos : 1 ≤ k := Nat.succ_pos _
    have cut : clipped q z k = k := by
      dsimp [k, Indexed.window, clipped, Phase.cap]
      omega
    have yes : totalFlex hh S T z k = TrialTrace.actual S W m q r A z k :=
      (eq z k pos).trans (congrArg (TrialTrace.actual S W m q r A z) cut)
    rw [show totalFlex hh S T z (Indexed.window (q z) (List.ofFn x)) = _ from yes]
  have nn (z : ℕ) : 0 ≤ E z := by
    rw [show E z = _ from law z, TrialTrace.RowMean.square p D N L A z]
    exact expect_nonneg fun _ _ => sq_nonneg _
  refine ⟨n,hn,box,Z,u,ht,hu,hk',se',err',fixed,?_,nn,energy,?_⟩
  · intro z x y
    exact Finset.expect_congr rfl fun i _ => fixed z (List.ofFn i) x y
  have : ∀ z, Countable (P z).SK := fun z => (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z => (S.key z).injective.countable
  have cut_eq : Levels.Family.cut q (totalFlex hh S T) = totalFlex hh S T :=
    funext fun z => funext fun k => (Disclosure.flex_capped hh S T z k).symm
  rw [HeightGuard.iff_ki room err p, Phase.Private.flex_eq,
    row_small_iff (bounded p.size.queries) (totalFlex hh S T) E nn energy, cut_eq]

#print axioms row_energy
#print axioms row_small_iff
#print axioms exact_program

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar
end
