module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceDegree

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

def Exact (f : Finset Nat → ℝ) (R D : Finset Nat) (d : Nat) : Prop :=
  f R = f D ∧ Degree f D d

theorem of_few {f : Finset Nat → ℝ} {R D : Finset Nat} {d : Nat} (sub : D ⊆ R)
    (inside : support f R ⊆ D) (few : (support f R).card ≤ d) : Exact f R D d :=
  ⟨same_value sub inside,degree_of_card ((card_le_card (depends_subset sub)).trans few)⟩

def Check (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, ∀ l ∈ pool S T z k i j,
    let t := finish S m q z k i j l
    Screen.Accept k i.val t →
      Exact (weight S T z k i j l) (range (q z+1)) (domain m q z k i t) d

def Few (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (d z : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i j, ∀ l ∈ pool S T z k i j,
    let t := finish S m q z k i j l
    let R := range (q z+1)
    let f := weight S T z k i j l
    Screen.Accept k i.val t → ∃ G : Finset Nat, G.card ≤ d ∧
      (∀ x ∈ G, high m q z k {x} i t) ∧ ∀ x ∈ R, Census.Asks x l → x ∉ G →
        ∀ J ⊆ R, f (insert x J) = f J

theorem Few.check {d : Nat} (ok : Few S T d z) : Check S T d z := by
  intro k lo hi i j l mem t hit
  obtain ⟨G,few,good,same⟩ := ok k lo hi i j l mem hit
  have sub : support (weight S T z k i j l) (range (q z+1)) ⊆ G := by
    intro x h
    by_contra out
    obtain ⟨inR,J,le,diff⟩ := mem_filter.mp h
    exact diff (same x inR (only_asks _ _ _ _ _ h) out J le)
  refine of_few (filter_subset _ _) ?_ ((card_le_card sub).trans few)
  exact fun x h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,good x (sub h)⟩

theorem Check.zero {d : Nat} (ok : Check S T d z) (k : Nat) (lo : 1 ≤ k) :
    Polar.rest S T d z k = 0 := by
  rw [collect]
  have hlo := clipped_pos q z lo
  have hhi := clipped_le q z k
  refine sum_eq_zero fun i _ ↦ ?_
  unfold mean
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun l mem ↦ ?_
  rw [term_eq S T d z _ hlo hhi]
  split
  · rename_i hit
    have agree := ok _ hlo hhi i j l mem hit
    rw [agree.2.exact (filter_subset _ _),agree.1,sub_self]
  rfl

theorem tiny {d : Nat} (ok : ∀ᶠ z in Filter.atTop, Check S T d z) :
    UniformSmall (magnitude (Polar.rest S T d)) := by
  obtain ⟨N,after⟩ := Filter.eventually_atTop.mp ok
  refine UniformSmall.iff_accuracy.mpr fun e ↦ ⟨N,fun z hz k hk ↦ ?_⟩
  simp [magnitude,(after z hz).zero k hk]

end Influence

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
