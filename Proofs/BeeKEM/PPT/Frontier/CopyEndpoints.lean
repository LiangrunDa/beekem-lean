module

public import Proofs.BeeKEM.PPT.Frontier.CopyPortion

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

open MeasureTheory
open Training (side Draws)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {D : Phase.Private.Original P bits m σ r}
    {p : Inputs S W m q r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (b : Bool) (z k : Nat)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem plain (A : Player (P z) (bits z) (m z)) :
    portion S m q z k b (fun _ ↦ A) =
      Plain.rate (q := q z) (Varying.positive q z) (S.K z) (S.e z) (S.S z) A k b := by
  rw [portion,Data.derivedEvent,Data.original]
  rfl

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem portion_fixed (u : Bank (P z) (m z) (q z))
    (C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) (σ z)) :
    portion S m q z k b (fun _ ↦ hidden u C (S.fill z) k) =
      portion S m q z k b (fun _ ↦ (actor u C).player (q z+1)) := by
  unfold portion
  apply congrArg (Measure.real _)
  ext ω
  rw [realize]
  exact score u C _ _ k (S.fill z) ω (fun _ ↦ b)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem portion_actual (C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) (σ z)) :
    portion S m q z k b (fun x ↦ hidden (bank (Varying.positive q z) x) C (S.fill z) k) =
      portion S m q z k b (fun _ ↦ C.player (q z+1)) := by
  let hh := Varying.positive q z
  let G := generate (m z) (q z) (Varying.height q z) hh (S.K z) (S.e z)
  let μ := draws (S.S z) (m z) (q z) (Varying.height q z)
  have fst : MeasurePreserving Prod.fst (law μ (uniform (bits z))) μ := measurePreserving_fst
  refine measureReal_congr ((fst.quasiMeasurePreserving.ae
    (Wide.valid (S.S z) _ _ _ (S.consistent z))).mono fun ω ok ↦ ?_)
  have eq := score (bank hh ω.1) C G Data.unchanged k (S.fill z) ω (fun _ ↦ b)
  rw [honest_run C k ω _ ok] at eq
  exact eq

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

noncomputable def raw (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (b : Bool) (z k : Nat) : ℝ :=
  mean fun t : Fin (count r z) ↦ Plain.rate (q := q z) (Varying.positive q z) (S.K z)
    (S.e z) (S.S z) (rawPlayer q D t.val z) k b

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem start : rate S D q b z k 0 = raw S D q b z k := by
  unfold rate raw
  refine congrArg mean (funext fun t ↦ ?_)
  simp only [mix_zero, Lottery.Retry.mean_const (Phase.Private.positive (Training.width S m q) z),
    rawPlayer, Actor.originals, Phase.Private.fix_eq]
  exact (portion_actual (σ := σ) S q b z k (D z t).value).trans (plain S q b z k _)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem finish :
    rate S D q b z k (seats (m z) (q z)) = raw S (independent S q D) q b z k := by
  unfold rate raw
  refine Eq.trans ?_ (Extra.split r (Training.width S m q) z _).symm
  refine congrArg mean (funext fun t ↦ congrArg mean (funext fun l ↦ ?_))
  simp only [mix_full, rawPlayer, Actor.originals, Phase.Private.fix_eq, independent_join]
  exact (portion_fixed (σ := σ) S q b z k _ (D z t).value).trans (plain S q b z k _)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem total : totalRaw m q (Varying.height q) (Varying.positive q) S D z k =
    raw S D q true z k - raw S D q false z k := by
  simp only [totalRaw,Phase.Randomize.avg,Residual.rawTotal,raw,diff,mean,
    Finset.sum_sub_distrib,sub_div]

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
