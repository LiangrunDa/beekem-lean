module

public import Proofs.BeeKEM.PPT.Frontier.PathFinal
import CslibFrontier.Tactic.RealizePPT

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean mean_const)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def pairAt (S : Setup P bits) (z : Nat) (i : Fin (2 ^ (S.pairs z).length)) :=
  ((S.pairs z).run ((rank _).symm i)).value

theorem toss_mean (n : Nat) (g : Word → PMF Bool) :
    ((PPT.toss n).bind g true).toReal =
      mean (fun a : Fin (2 ^ n) ↦ (g (List.ofFn ((rank _).symm a)) true).toReal) := by
  rw [PPT.toss, PMF.bind_map, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [MeasureTheory.Measure.toPMF_apply, IdealSecret.uniform_singleton,
    Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div, ← Finset.mul_sum, mean, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_inv_mul]
  rw [(rank n).symm.sum_comp (fun t ↦ (g (List.ofFn t) true).toReal)]

private abbrev TestInput := ((Nat × Nat) × Word) × Word
private def inputCode := encProd (encProd (encProd encUnary encUnary) encBits) encBits

private noncomputable def reader (S : Setup P bits) (C : Local) (N : Nat → Nat)
    (f : TestInput → Bool) (keep : Bool) (z k : Nat) (x : Word) : ProbComp Bool := do
  let t ← BitString.sampleList (S.pairs z).length
  let a ← BitString.sampleList (N z)
  let pk := if keep then left x else (C.pair (z,t)).1
  return f (((z,k),pair pk (right x)),a)

private theorem reader_time (p : Inputs S W m q r) {N : Nat → Nat}
    (fast : ComputableInPolyTime N encUnary encUnary)
    (f : TestInput → Bool) (time : ComputableInPolyTime f inputCode encBool) (keep : Bool) :
    IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBool
      (fun a ↦ reader S p.program N f keep a.1.1 a.1.2 a.2) := by
  have size := p.size.pairs
  have localPair := p.good.time.pair
  unfold inputCode at time
  cases keep <;> simp only [reader, ite_true, Bool.false_eq_true, ite_false] <;> realize_ppt

private noncomputable def score (p : Inputs S W m q r) (N : Nat → Nat)
    (f : TestInput → Bool) (keep b : Bool) (z k : Nat) : ℝ :=
  ((drawRoot S p.program b z >>= reader S p.program N f keep z k).eval true).toReal

private def bitsAt {n : Nat} (a : Fin (2 ^ n)) : Word := List.ofFn ((rank _).symm a)

private theorem score_formula (p : Inputs S W m q r) (N : Nat → Nat) (f : TestInput → Bool)
    (keep b : Bool) (z k : Nat) :
    score p N f keep b z k =
      mean fun i ↦ mean fun y : Fin (2 ^ bits z) ↦ mean fun j ↦ mean fun a : Fin (2 ^ N z) ↦
        if f (((z,k),pair (W.pk z (pairAt S z (if keep then i else j)).1)
            (if b then message S z (pairAt S z i).2 else bitsAt y)),bitsAt a)
        then (1 : ℝ) else 0 := by
  simp only [score, ProbComp.eval_bind, draw_root_law, sampleRoot, PMF.bind_bind, PMF.bind_map,
    Function.comp_apply, reader, BitString.eval_sampleList, ← toss_eq, ProbComp.eval_pure,
    toss_mean, p.good.keys z, left, right, unpair_frame, pairAt, bitsAt, PMF.pure_apply,
    apply_ite ENNReal.toReal]
  cases keep <;> simp

private theorem reverse_three {m n l : Nat} (f : Fin m → Fin n → Fin l → ℝ) :
    (mean fun i ↦ mean fun j ↦ mean fun a ↦ f i j a) =
      mean fun a ↦ mean fun j ↦ mean fun i ↦ f i j a := by
  rw [Phase.Learning.mean_switch (fun i j ↦ mean (f i j)),
    Phase.Learning.mean_switch (fun a j ↦ mean (fun i ↦ f i j a))]
  exact congrArg mean (funext fun j ↦ Phase.Learning.mean_switch (fun i a ↦ f i j a))

private theorem common (p : Inputs S W m q r) (N : Nat → Nat) (f : TestInput → Bool)
    (z k : Nat) :
    score p N f true false z k = score p N f false false z k := by
  have pos : ∀ n : Nat, 0 < 2 ^ n := fun _ ↦ by positivity
  simp only [score_formula, ite_true, Bool.false_eq_true, ite_false, mean_const (pos _)]
  exact Phase.Learning.mean_switch _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK]

private theorem score_small (p : Inputs S W m q r) (out : Root S W) {N L : Nat → Nat}
    (fast : ComputableInPolyTime N encUnary encUnary) (bound : PolyBound L)
    (f : TestInput → Bool) (time : ComputableInPolyTime f inputCode encBool) (keep : Bool) :
    WindowSmall L (fun z k ↦ |score p N f keep true z k - score p N f keep false z k|) := by
  have law (b : Bool) (z : Nat) : (drawRoot S p.program b z).eval =
      rootLaw S (W.rootInput bits frame) b z :=
    (draw_root_law S p.program b z).trans (sample_root frame p.good.keys b z)
  have sec : ComputationallyIndistinguishable (fun z ↦ (drawRoot S p.program true z).eval)
      (fun z ↦ (drawRoot S p.program false z).eval) := by
    simpa only [law] using! out
  obtain ⟨B,hB,le⟩ := clock bound
  have draws := draw_root_time p.size.secret p.size.pairs p.good.time
  exact window_small (g := fun b z k ↦
    (drawRoot S p.program b z >>= reader S p.program N f keep z k).eval) le
    (sec.uniform_bound (draws true) (draws false) hB (reader S p.program N f keep)
      (reader_time p fast f time keep))

theorem root_product (p : Inputs S W m q r) (out : Root S W) {N L : Nat → Nat}
    (fast : ComputableInPolyTime N encUnary encUnary) (bound : PolyBound L)
    (f : ((Nat × Nat) × Word) × Word → Bool)
    (time : ComputableInPolyTime f
      (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool) :
    WindowSmall L (fun z k ↦
      |(mean fun a : Fin (2 ^ N z) ↦ mean fun i ↦
        if f (((z,k),pair (W.pk z (pairAt S z i).1) (message S z (pairAt S z i).2)),
          List.ofFn ((rank _).symm a)) then (1 : ℝ) else 0) -
       (mean fun a : Fin (2 ^ N z) ↦ mean fun i ↦ mean fun j ↦
        if f (((z,k),pair (W.pk z (pairAt S z i).1) (message S z (pairAt S z j).2)),
          List.ofFn ((rank _).symm a)) then (1 : ℝ) else 0)|) := by
  obtain ⟨ε,hε,u⟩ := score_small p out fast bound f time true
  obtain ⟨δ,hδ,v⟩ := score_small p out fast bound f time false
  refine ⟨fun z ↦ ε z + δ z, (hε.add hδ).mono (fun _ ↦ ENNReal.ofReal_add_le), ?_⟩
  intro z k lo hi
  have gap : |score p N f true true z k - score p N f false true z k| ≤ ε z + δ z := by
    refine (abs_sub_le _ (score p N f true false z k) _).trans
      (add_le_add (u z k lo hi) ?_)
    rw [common, abs_sub_comm]
    exact v z k lo hi
  have pos : ∀ n : Nat, 0 < 2 ^ n := fun _ ↦ by positivity
  simp only [score_formula, ite_true, Bool.false_eq_true, ite_false, mean_const (pos _)] at gap
  rw [Phase.Learning.mean_switch, reverse_three] at gap
  exact gap

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
