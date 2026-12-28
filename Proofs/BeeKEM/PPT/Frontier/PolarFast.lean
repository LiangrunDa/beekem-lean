module

public import Proofs.BeeKEM.PPT.Frontier.PolarFlags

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

namespace Polar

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

variable {I J : Flags r}

theorem Fast.screen (p : Inputs S W m q r) (ok : Fast r I) : ScreenLog.Fast q (plan m r I) := by
  obtain ⟨f,hf,eq⟩ := ok
  let g : TrimClient.Code := fun a ↦
    if f ((a.1.1.1,a.2),a.1.2.1) then min a.1.1.2 (q a.1.1.1 + 2) else 0
  refine ⟨g,?_,?_⟩
  · have a := ComputableInPolyTime.fst TrimClient.indexEncoding encBits
    have tape := ComputableInPolyTime.snd TrimClient.indexEncoding encBits
    have z := a.fst'.fst'
    have flag := hf.comp ((z.prod tape).prod a.snd'.fst')
    have lim := unary_min.comp (a.fst'.snd'.prod (unary_add' (p.size.queries.comp z) (.const 2)))
    exact flag.ite lim (.const 0)
  intro z k a d x
  dsimp only [g,plan,mask]
  simp only [eq]
  rfl

theorem Fast.empty (r : Nat → Nat) : Fast r (fun _ _ ↦ ∅) :=
  ⟨fun _ ↦ false,.const false,fun _ _ _ ↦ by simp⟩

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
