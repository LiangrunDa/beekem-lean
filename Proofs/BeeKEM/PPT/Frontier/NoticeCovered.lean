module

public import Proofs.BeeKEM.PPT.Frontier.NoticeLoss

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Notice

open Phase.Private.Window
open Moving (size)

open Phase.Private (fix flexPlayer totalFlex)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude Amount)
open Layers (loss flexGain FlexBody)
open Levels.Family (cut scale_small)
open scoped ENNReal
variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Signal P q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def Covered (S : Setup P bits) (Y : Signal P q r s)
    (G : Moving.Plans m q L (Extra.width r s)) (T : Phase.Private.Tagged P bits m q σ r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)),
  ∀ᵐ x ∂draws (S.S z) (m z) (q z) (Varying.height q z), ∀ y,
    let t := Groups.transcript (Varying.positive q z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer T a.val z) x y
    Screen.Accept k i.val t → admits Y G z k a i (Derived.tags x) t

theorem Covered.zero (ok : Covered S Y G T) :
    ∀ z k, 1 ≤ k → cut q (missed S Y G (fun _ ↦ T)) z k = 0 := by
  intro z k hp
  let j := clipped q z k
  simp only [cut,missed,mean]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun i _ ↦ ?_))
  have clear := ok z j (clipped_pos q z hp) (clipped_le q z k) a i
  let A := flexPlayer T a.val z
  let F := transform S m q z
  have zero (u : Bool) :
      Adaptive.axisRate (pos z) (S.K z) (S.e z) F j A i (S.S z)
        (fun x t ↦ Screen.Accept j i.val t ∧ ¬admits Y G z j a i (Derived.tags x) t) u = 0 := by
    let E := {x | ∀ y,
      let t := Groups.transcript (pos z) (S.K z) (S.e z) F j A x y
      Screen.Accept j i.val t → admits Y G z j a i (Derived.tags x) t}
    have null : draws (S.S z) (m z) (q z) (H z) Eᶜ = 0 := ae_iff.mp clear
    let μ := law (draws (S.S z) (m z) (q z) (H z)) (uniform (bits z))
    have outside : μ (Eᶜ ×ˢ Set.univ) = 0 := by
      dsimp only [μ,law]
      rw [Measure.prod_prod,null,zero_mul]
    rw [Adaptive.axisRate,measureReal_def]
    refine Eq.trans (congrArg ENNReal.toReal (measure_mono_null ?_ outside)) ENNReal.toReal_zero
    rintro ⟨x,y⟩ hit
    refine ⟨fun good ↦ ?_, Set.mem_univ _⟩
    obtain ⟨v,eq,_⟩ := Screen.simulate (fun _ ↦ true)
      (generate (m z) (q z) (H z) (pos z) (S.K z) (S.e z)) F j (A (Derived.tags x)) x
      (ReadTree.cut (FlexEnd.At.cut i u) y)
    have view : Groups.outcome (pos z) (S.K z) (S.e z) F j A i u (x,y) =
        Groups.transcript (pos z) (S.K z) (S.e z) F j A x v := eq
    exact hit.2 (view.symm ▸ good v (view ▸ hit.1))
  rw [diff,zero,zero,sub_zero]

end Notice

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
