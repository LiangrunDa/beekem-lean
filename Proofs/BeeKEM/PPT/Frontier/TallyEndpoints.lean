module

public import Proofs.BeeKEM.PPT.Frontier.TallyPortion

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

open Copies

namespace Tally

open MeasureTheory
open Training (side Draws)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}
    {p : Inputs S W m q r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (b : Bool) (z k : Nat)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem portion_fixed (u : Bank (P z) (m z) (q z))
    {τ : Type} (C : Policy (P z) (m z) (q z) (bits z) τ) :
    portion S m q z k b (fun x ↦ hidden u (C (Derived.tags x)) (S.fill z) k) =
      Derived.rate (Varying.positive q z) (S.K z) (S.e z) (S.enc z) (S.decode z)
        (S.S z) (fun ids ↦ (actor u (C ids)).player (q z+1)) k b := by
  unfold portion Derived.rate
  apply congrArg (Measure.real _)
  ext ω
  simp only [Data.derivedEvent,Set.mem_ofPred_eq,realize]
  exact score u _ _ _ k (S.fill z) ω (fun _ ↦ b)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem portion_actual {τ : Type} (C : Policy (P z) (m z) (q z) (bits z) τ) :
    portion S m q z k b (fun x ↦ hidden (bank (Varying.positive q z) x)
      (C (Derived.tags x)) (S.fill z) k) =
      Derived.rate (Varying.positive q z) (S.K z) (S.e z) (S.enc z) (S.decode z)
        (S.S z) (fun ids ↦ (C ids).player (q z+1)) k b := by
  let hh := Varying.positive q z
  let G := generate (m z) (q z) (Varying.height q z) hh (S.K z) (S.e z)
  let μ := draws (S.S z) (m z) (q z) (Varying.height q z)
  have fst : MeasurePreserving Prod.fst (law μ (uniform (bits z))) μ := measurePreserving_fst
  refine measureReal_congr ((fst.quasiMeasurePreserving.ae
    (Wide.valid (S.S z) _ _ _ (S.consistent z))).mono fun ω ok ↦ ?_)
  have eq := score (bank hh ω.1) (C (Derived.tags ω.1)) G
    (Derived.transform (S.enc z) (S.decode z)) k (S.fill z) ω (fun _ ↦ b)
  rw [mapped_run _ k ω _ ok] at eq
  exact eq

noncomputable def initial (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (b : Bool) (z k : Nat) : ℝ :=
  mean fun t : Fin (count r z) ↦ Derived.rate (Varying.positive q z) (S.K z) (S.e z)
    (S.enc z) (S.decode z) (S.S z) (flexPlayer T t.val z) k b

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem start : rate S T b z k 0 = initial S T b z k := by
  unfold rate initial
  refine congrArg mean (funext fun t ↦ ?_)
  simp only [mix_zero, Lottery.Retry.mean_const (Phase.Private.positive (Training.width S m q) z),
    flexPlayer, Actor.tagged, Phase.Private.fix_eq]
  exact portion_actual S b z k (fun ids ↦ ((T z t).value ids).value)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem finish :
    rate S T b z k (Copies.seats (m z) (q z)) = initial S (independent S q T) b z k := by
  unfold rate initial
  refine Eq.trans ?_ (Extra.split r (Training.width S m q) z _).symm
  refine congrArg mean (funext fun t ↦ congrArg mean (funext fun l ↦ ?_))
  let u := bank (Varying.positive q z) (side S m q z l).1.1.1
  have rep : Actor.select (independent S q T z (Extra.join r (Training.width S m q) z (t,l))).value =
      fun ids ↦ (actor u ((T z t).value ids).value).player (q z+1) := by
    funext ids
    rw [Actor.select, independent_join]
  simp only [mix_full, flexPlayer, Actor.tagged, Phase.Private.fix_eq, rep]
  exact portion_fixed S b z k _ (fun ids ↦ ((T z t).value ids).value)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
 in

theorem total : totalFlex (Varying.positive q) S T z k =
    initial S T true z k - initial S T false z k := by
  simp only [totalFlex,Phase.Randomize.avg,Residual.flexTotal,initial,diff,mean,
    Finset.sum_sub_distrib,sub_div]

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
