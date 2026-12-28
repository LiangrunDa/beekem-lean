module

public import Proofs.BeeKEM.PPT.Frontier.GroupedBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Grouped

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Classical

open Notice (transform)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Residual (magnitude Amount)
open Lottery.Retry (mean mean_diff)
open Training (flexActors)
open scoped ENNReal

open Census (Board Voters Line scene starts)
open Finset
open Polar (delta)

open Polar (Flags Fast)
open Levels.Family (cut)
open Moving (available)

open Influence (weight finish pool cost)
open Phase.Learning (mean_switch mean_sum)

variable {I : Flags r} {c : Index}

theorem screen_time (p : Inputs S W m q r) (hc : Efficient c) (ok : Fast r I) :
    ScreenLog.Fast q (plan m r c I) := by
  obtain ⟨f,hf,eq⟩ := ok
  let g : TrimClient.Code := fun a ↦
    if f ((a.1.1.1,a.2),c a.1.2.1 a.1.2.2) then min a.1.1.2 (q a.1.1.1 + 2) else 0
  refine ⟨g,?_,?_⟩
  · have a := ComputableInPolyTime.fst TrimClient.indexEncoding encBits
    have tape := ComputableInPolyTime.snd TrimClient.indexEncoding encBits
    have z := a.fst'.fst'
    have flag := hf.comp ((z.prod tape).prod (hc.comp a.snd'))
    have lim := unary_min.comp (a.fst'.snd'.prod (unary_add' (p.size.queries.comp z) (.const 2)))
    exact flag.ite lim (.const 0)
  intro z k a d x
  dsimp only [g,plan,mask]
  simp only [eq]
  rfl

theorem constant (r : Nat → Nat) (I : Finset Nat) : Fast r (fun _ _ ↦ I) := by
  induction I using Finset.induction_on with
  | empty => exact Polar.Fast.empty _
  | @insert a I _ ih =>
    obtain ⟨f,fast,ok⟩ := ih
    have t := ComputableInPolyTime.snd (encProd encUnary encBits) encUnary
    exact ⟨fun v ↦ decide (v.2 = a) || f v, bool_or' (t.decide_eq' (.const a)) fast,
      fun z b i ↦ by simp [ok]⟩

def user : Index := fun _ u ↦ u

theorem user_time : Efficient user := ComputableInPolyTime.snd encUnary encUnary

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
