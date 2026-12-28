module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceApprox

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

namespace Influence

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
open Polar (delta high rest)

def Degree (f : Finset Nat → ℝ) (D : Finset Nat) (d : Nat) : Prop :=
  ∀ B ⊆ D, d < B.card → delta f B = 0

theorem Degree.exact {f : Finset Nat → ℝ} {R D : Finset Nat} {d : Nat}
    (ok : Degree f D d) (sub : D ⊆ R) : partialSum f R D d = f D := by
  rw [partialSum,← sum_filter]
  refine Eq.trans ?_ (Polar.expansion f D)
  refine sum_subset (fun B hB ↦ mem_powerset.mpr (mem_filter.mp hB).2.2) ?_
  intro B mem out
  refine ok B (mem_powerset.mp mem) (lt_of_not_ge fun le ↦ out ?_)
  exact mem_filter.mpr ⟨powerset_mono.mpr sub mem,le,mem_powerset.mp mem⟩

theorem degree_of_card {f : Finset Nat → ℝ} {D : Finset Nat} {d : Nat}
    (ok : (support f D).card ≤ d) : Degree f D d :=
  fun B sub large ↦ delta_zero f D B sub fun h ↦ large.not_ge ((card_le_card h).trans ok)

theorem depends_subset {f : Finset Nat → ℝ} {R D : Finset Nat} (sub : D ⊆ R) :
    support f D ⊆ support f R := by
  intro x mem
  obtain ⟨one,J,inc,diff⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨sub one,J,inc.trans sub,diff⟩

theorem same_value {f : Finset Nat → ℝ} {R D : Finset Nat} (sub : D ⊆ R)
    (ok : support f R ⊆ D) : f R = f D := by
  rw [← Polar.expansion f R,← Polar.expansion f D]
  symm
  exact sum_subset (powerset_mono.mpr sub) fun B mem out ↦
    delta_zero f R B (mem_powerset.mp mem) fun h ↦ out (mem_powerset.mpr (h.trans ok))

theorem ask_bound {U : Type} [DecidableEq U] {P : Suite} {n r d : Nat} (B : Board U P n)
    (A : Voters U P n r) (fill : P.SK) (l : Line U) (D : Finset Nat)
    (few : (D.filter fun x ↦ Census.Asks x l).card ≤ d) :
    Degree (margin B A fill l) D d := by
  apply degree_of_card
  refine le_trans (card_le_card ?_) few
  exact fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,only_asks B A fill l D h⟩

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
