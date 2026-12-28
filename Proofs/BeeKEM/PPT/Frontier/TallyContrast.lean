module

public import Proofs.BeeKEM.PPT.Frontier.TallyTicket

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

def point (b : Bool) : ℝ := if b then 1 else 0

noncomputable def contrast (S : Setup P bits) (W : Wire P) (z : Nat)
    (read : Word → Bool) : ℝ :=
  (mean fun i ↦ point (read (pairCode S W z (pairAt S z i)))) -
    (mean fun i ↦ mean fun j ↦
      point (read (pairCode S W z ((pairAt S z i).1,(pairAt S z j).2))))

noncomputable def gap (S : Setup P bits) (W : Wire P) (N : Nat → Nat) (f : Reader)
    (z k : Nat) : ℝ :=
  mean fun t : Fin (count N z) ↦ contrast S W z (fun w ↦ f (((z,k),w),toss t))

theorem gap_eq (S : Setup P bits) (W : Wire P) (N : Nat → Nat) (f : Reader) (z k : Nat) :
    gap S W N f z k =
      (mean fun t : Fin (count N z) ↦ mean fun i ↦
        point (f (((z,k),pairCode S W z (pairAt S z i)),toss t))) -
      (mean fun t : Fin (count N z) ↦ mean fun i ↦ mean fun j ↦
        point (f (((z,k),pairCode S W z ((pairAt S z i).1,(pairAt S z j).2)),toss t))) := by
  simp only [gap,contrast,mean,Finset.sum_sub_distrib,sub_div]

open Lottery.Retry (mean_const)
open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)

theorem negative (S : Setup P bits) (W : Wire P) (z : Nat) (read : Word → Bool) :
    contrast S W z (fun x ↦ !(read x)) = -(contrast S W z read) := by
  have neg (b : Bool) : point (!b) = 1 - point b := by cases b <;> simp [point]
  have cmp {l : Nat} (pos : 0 < l) (u : Fin l → ℝ) :
      (mean fun i ↦ 1 - u i) = 1 - mean u :=
    (mean_subtract _ _).symm.trans (congrArg (· - _) (mean_const pos 1))
  have pos : 0 < 2 ^ (S.pairs z).length := by positivity
  simp only [contrast,neg,cmp pos]
  ring

theorem nil (S : Setup P bits) (W : Wire P) (z : Nat) :
    contrast S W z (fun _ ↦ false) = 0 := by
  have pos : 0 < 2 ^ (S.pairs z).length := by positivity
  simp only [contrast,mean_const pos,sub_self]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem small_of_root (p : Inputs S W m q r) (out : Root S W) {N : Nat → Nat}
    (time : Turing.MultiTapeTM.ComputableInPolyTime N Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (f : Reader) (fast : Efficient f) :
    WindowSmall q (fun z k ↦ |gap S W N f z k|) := by
  simp only [gap_eq]
  exact root_product p out time (bounded p.size.queries) f fast

end Tally

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
