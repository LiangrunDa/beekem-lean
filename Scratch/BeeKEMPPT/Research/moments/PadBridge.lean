import Scratch.BeeKEMPPT.PadExperiment
import Scratch.BeeKEMPPT.Research.fresh_joint.Rectangle

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad.Bridge

open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair right right_pair)
open JointRows.Bee (gen read)
open JointRows.Bee.Rect (eval_tape)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (T : Test → Bool) (u : ℕ → ℕ)

def lift : Scalar.Test → Bool := fun v ↦
  T (v.1, v.2.1, p.program.share (v.1, v.2.2.2.1, right v.2.2.1), v.2.2.2.2)

theorem lift_time (hT : Time T) : Scalar.Time (lift p T) := by
  have hs := p.good.time.share
  unfold Time code at hT
  unfold Scalar.Time Scalar.code lift
  fun_prop

def localRun (b : Bool) (z : ℕ) (k : Word) : ProbComp Bool := do
  let ω ← BitString.sampleList (u z)
  let x ← gen p z
  let y ← gen p z
  let t ← BitString.sampleList (S.coins z).length
  let v ← BitString.sampleList (bits z)
  let c := p.program.encrypt (((z, x.2), k), t)
  let key := if b then p.program.share (z, y.1, x.2) else v
  return T (z, ω, k, x.1, y.1, c, key)

def probe (b : Bool) (z : ℕ) (w : Word) : ProbComp Bool :=
  localRun p T u b z (right w)

theorem probe_time (hT : Time T) (hu : ComputableInPolyTime u encUnary encUnary) (b : Bool) :
    IsPPT encBool (probe p T u b) := by
  have hg := p.good.time.pair
  have hs := p.good.time.share
  have he := p.good.time.encrypt
  have hp := p.size.pairs
  have hc := p.size.coins
  have hw := p.size.secret
  unfold Time code at hT
  cases b <;> realize_ppt [probe, localRun, gen]

private theorem bit (x : Bool) : (PMF.pure x true).toReal = if x then 1 else 0 := by
  cases x <;> simp [PMF.pure_apply]

def score (b : Bool) (z : ℕ) (k : Bits (bits z)) : ℝ :=
  (ProbComp.eval (localRun p T u b z (List.ofFn k)) true).toReal

theorem score_gap (z : ℕ) (k : Bits (bits z)) :
    score p T u true z k - score p T u false z k =
      𝔼 ω : Bits (u z), atKeys S W T z (List.ofFn ω) k k := by
  simp only [score, localRun, gen, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, eval_tape, bit, p.good.keys z,
    p.good.encrypt z, p.good.share z, Bool.false_eq_true, ↓reduceIte, Fintype.expect_const]
  simp only [atKeys, value, observe, Setup.enc, Equiv.apply_symm_apply, expect_sub_distrib]
  rfl

abbrev Seed (S : Setup P bits) (z : ℕ) := Bits (S.pairs z).length

def oldKey (S : Setup P bits) (z : ℕ) (a f : Seed S z) : Bits (bits z) :=
  S.key z ((P z).share ((S.pairs z).run f).value.1 ((S.pairs z).run a).value.2)

private theorem swap (S : Setup P bits) (z : ℕ) (a f : Seed S z) :
    (P z).share ((S.pairs z).run a).value.1 ((S.pairs z).run f).value.2 =
      (P z).share ((S.pairs z).run f).value.1 ((S.pairs z).run a).value.2 := by
  rw [← S.pointwise z f, ← S.pointwise z a, (S.K z).symmetry]

theorem scalar_eq (z : ℕ) :
    Scalar.mean S W (lift p T) u z =
      𝔼 ω : Bits (u z), 𝔼 a, 𝔼 f,
        atKeys S W T z (List.ofFn ω) (oldKey S z a f) (oldKey S z a f) := by
  refine expect_congr rfl fun ω _ ↦ expect_congr rfl fun a _ ↦ expect_congr rfl fun f _ ↦ ?_
  simp only [Record.trial, Scalar.observe, lift, Fields.pairCode, right_pair, p.good.share z,
    atKeys, value, observe, oldKey, Setup.enc, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    swap S z a f]

private theorem frame_pair (x y : Word) : frame (x, y) = pair x y := rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

def outcome (mode b : Bool) (z : ℕ) : ℝ :=
  (read (S := S) (w := W) mode (probe p T u b) z true).toReal

theorem outcome_eq (mode b : Bool) (z : ℕ) :
    outcome p T u mode b z =
      𝔼 a : Seed S z, 𝔼 f : Seed S z, 𝔼 k : Bits (bits z),
        score p T u b z (if mode then oldKey S z a f else k) := by
  unfold outcome JointRows.Bee.read
  rw [← sample_key frame p.good.keys p.good.share]
  cases mode <;>
    simp only [sampleKey, toss_eq, Crypto.distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, frame_pair, probe, right_pair,
      Bool.false_eq_true, ↓reduceIte, eval_tape, score, oldKey, p.good.keys z, p.good.share z,
      Setup.enc]

theorem real_gap (z : ℕ) :
    outcome p T u true true z - outcome p T u true false z =
      Scalar.mean S W (lift p T) u z := by
  simp only [outcome_eq, ite_true, Fintype.expect_const, ← expect_sub_distrib, score_gap,
    scalar_eq]
  exact Eq.trans (expect_congr rfl fun _ _ ↦ expect_comm _ _ _) (expect_comm _ _ _)

theorem fair_gap (z : ℕ) :
    outcome p T u false true z - outcome p T u false false z = together S W T u z := by
  simp only [outcome_eq, Bool.false_eq_true, ite_false, Fintype.expect_const,
    ← expect_sub_distrib, score_gap, together]
  exact expect_comm _ _ _

private theorem shift (a b c d : ℝ) : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
  rw [show (a - b) - (c - d) = (a - c) - (b - d) by abel]
  exact abs_sub _ _

theorem close (hk : HKR S W) (hT : Time T) (hu : ComputableInPolyTime u encUnary encUnary) :
    Cslib.Crypto.Negligible (fun z ↦
      ‖Scalar.mean S W (lift p T) u z - together S W T u z‖₊) := by
  have side (b : Bool) : Cslib.Crypto.Negligible (fun z ↦ Crypto.Game.advantage
      (read (S := S) (w := W) true (probe p T u b) z)
      (read (S := S) (w := W) false (probe p T u b) z)) :=
    hk _ (probe_time p T u hT hu b)
  refine Crypto.negligible_of_le ((side true).add (side false)) fun z ↦ ?_
  exact NNReal.coe_le_coe.mp (by
    simpa only [← real_gap p T u z, ← fair_gap p T u z, Pi.add_apply, NNReal.coe_add,
      coe_nnNorm, Real.norm_eq_abs, Crypto.Game.coe_advantage, Crypto.Game.coe_succProbability,
      outcome] using shift (outcome p T u true true z) (outcome p T u true false z)
        (outcome p T u false true z) (outcome p T u false false z))

include p in

theorem exists_scalar (hk : HKR S W) (hT : Time T)
    (hu : ComputableInPolyTime u encUnary encUnary) :
    ∃ Z, Scalar.Time Z ∧ Cslib.Crypto.Negligible (fun z ↦
      ‖Scalar.mean S W Z u z - together S W T u z‖₊) :=
  ⟨lift p T, lift_time p T hT, close p T u hk hT hu⟩

#print axioms lift
#print axioms lift_time
#print axioms localRun
#print axioms probe
#print axioms probe_time
#print axioms bit
#print axioms score
#print axioms score_gap
#print axioms Seed
#print axioms oldKey
#print axioms swap
#print axioms scalar_eq
#print axioms frame_pair
#print axioms outcome
#print axioms outcome_eq
#print axioms real_gap
#print axioms fair_gap
#print axioms shift
#print axioms close
#print axioms exists_scalar

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad.Bridge
end
