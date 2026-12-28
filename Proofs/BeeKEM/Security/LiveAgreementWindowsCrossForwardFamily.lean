module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossForwardBacklog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Forward

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

open Neighborhood (Coord)
open VCD.Input.Training
open Residual (magnitude)
open Lottery.Retry (mean_const)

def Limited (r B : Nat → Nat) : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
    let xs := histories hh S f X j.val z a
    let localSteps := ∀ t ∈ xs, ∀ i ∈ maxima (q z) t, Hops t i
    (∃ D : Finset (Coord (m z) (q z)),
      2^D.card ≤ B z ∧ Aligned xs D ∧ (D = ∅ ∨ localSteps)) ∨
      (∃ d, Neighborhood.size (m z) (q z) d ≤ B z ∧ Backlog (q z) d xs ∧ localSteps)

theorem noExceptions
    (agree : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      Aligned (histories hh S f X j.val z a) (∅ : Finset (Coord (m z) (q z)))) :
    Limited hh S f X r (fun _ ↦ 1) :=
  fun z a lo hi j ↦ .inl ⟨∅,by simp,agree z a lo hi j,.inl rfl⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh S f X} {B : Nat → Nat}

theorem Limited.universal (ok : Limited hh S f X r B)
    {z a : Nat} (lo : 1 ≤ a) (hi : a ≤ q z+2) (j : Fin (Private.count r z))
    (p : Nat) (le : B z ≤ p) (n : Nat) :
    Last.rejected (protocol S hh m q z) (S.S z) (f z) (X j.val z) a p n = 0 := by
  have fit := ok z a lo hi j
  have full (ω : Fin n → Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
      Panel.pass (q z) a p (fun i ↦ Last.front a (Joint.run a (protocol S hh m q z)
        (f z) (X j.val z) (ω i) false)) = true := by
    let Y (i : Fin n) := Last.front a (Joint.run a (protocol S hh m q z)
      (f z) (X j.val z) (ω i) false)
    have sub : Set.range Y ⊆ histories hh S f X j.val z a := by
      rintro _ ⟨i,rfl⟩
      exact Set.mem_range_self _
    have valid := history_log hh S f X j.val z a
    rcases fit with ⟨D,budget,closed,ready⟩ | ⟨d,budget,small,localSteps⟩
    · have passed : Panel.pass (q z) a (2^D.card) Y = true := by
        rcases ready with rfl|hops
        · simpa only [Finset.card_empty,pow_zero] using closed.noExceptions
            (fun t h ↦ ⟨(valid t h).1.toActual,(valid t h).2⟩) Y sub
        exact closed.pass valid hops Y sub
      obtain ⟨yes,width⟩ := Panel.pass_iff.mp passed
      exact Panel.pass_iff.mpr ⟨yes,width.trans (budget.trans le)⟩
    refine Panel.pass_iff.mpr ⟨?_,(small.width
      (fun t h ↦ ⟨(valid t h).1.toActual,(valid t h).2⟩) Y sub).trans (budget.trans le)⟩
    intro t h
    obtain ⟨log,safe⟩ := valid t (sub h)
    exact clear (maxima_roots _ _) log.toActual safe
      (fun i mem ↦ (localSteps t (sub h) i mem).local log)
  simp [Last.rejected,full]

theorem Limited.rare (ok : Limited hh S f X r B) (price : PolyBound B) :
    Last.Rare hh S f r X := by
  obtain ⟨i,large⟩ := VCD.dominates price
  refine ⟨i,fun d ↦ ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩⟩
  have good (j : Fin (Private.count r z)) := ok.universal (z := z)
    (cap_pos (q z+1) hk) (cap_le _ _) j _ (large z)
      (Panel.draws m q (Panel.double (VCD.budget i)) d z)
  simp [magnitude,Last.frequency,Randomize.avg,Cap.amount,good,mean_const (Private.positive r z)]

theorem rare_of_backlog (pm : PolyBound m) (pq : PolyBound q) (d : Nat)
    (ready : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      let xs := histories hh S f X j.val z a
      Backlog (q z) d xs ∧ ∀ t ∈ xs, ∀ i ∈ maxima (q z) t, Hops t i) :
    Last.Rare hh S f r X :=
  Limited.rare (fun z a lo hi j ↦ .inr ⟨d,le_rfl,ready z a lo hi j⟩)
    (Neighborhood.poly pm pq d)

end Observe.Windows.Cross.Projection.Forward

end Proofs.BeeKEM.Security.Live.Agreement
