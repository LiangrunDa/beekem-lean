module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossModes

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open VCD.Input.Training
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r B : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

namespace Causal

variable {L depth : Nat → Nat}

theorem real (j z a : Nat) : ∀ t ∈ histories hh S f X j z a, Exact t := by
  rintro _ ⟨ω,rfl⟩
  exact latest_exact (protocol S hh m q z) (f z) a ω (fun _ ↦ false)
    (X j z (Derived.tags ω.1)) a

def Grouped (r L depth : Nat → Nat) : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
    Bounded (q z) (depth z) (L z) (histories hh S f X j.val z a) ∧
      VCD.Clear (q z) a (histories hh S f X j.val z a)

theorem of_time
    (same : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      let xs := histories hh S f X j.val z a
      ∃ tag : Modes (m z) (q z) (L z), ∀ t ∈ xs, ∀ v ∈ xs, ∀ i ∈ maxima (q z) t,
        i ∈ maxima (q z) v → tag i t = tag i v → Past t v i)
    (timing : ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z),
      ∀ t ∈ histories hh S f X j.val z a,
      (maxima (q z) t).card ≤ depth z ∧ ∀ i ∈ maxima (q z) t, Handoff t.dag t.log i) :
    Grouped hh S f X r L depth := by
  intro z a lo hi j
  obtain ⟨label,plan⟩ := same z a lo hi j
  refine ⟨Bounded.of_past (fun t mem ↦ (real hh S f X _ _ _ t mem).toGround)
    (fun t h ↦ (timing _ _ lo hi j t h).1) label plan,?_⟩
  intro t hit
  obtain ⟨log,safe⟩ := history_log hh S f X _ _ _ _ hit
  exact (maxima_roots _ _).by_time log safe (timing _ _ lo hi j t hit).2

open Residual (magnitude)
open Lottery.Retry (mean_const)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh S f X}

theorem Grouped.universal (ok : Grouped hh S f X r L depth)
    {z a : Nat} (lo : 1 ≤ a) (hi : a ≤ q z+2) (j : Fin (Private.count r z))
    (p : Nat) (le : localPrice (q z) (L z) (depth z) ≤ p) (n : Nat) :
    Last.rejected (protocol S hh m q z) (S.S z) (f z) (X j.val z) a p n = 0 := by
  obtain ⟨fit,yes⟩ := ok _ _ lo hi j
  have full (ω : Fin n → Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
      Panel.pass (q z) a p (fun i ↦ Last.front a (Joint.run a (protocol S hh m q z)
        (f z) (X j.val z) (ω i) false)) = true := by
    let Y (i : Fin n) := Last.front a (Joint.run a (protocol S hh m q z)
      (f z) (X j.val z) (ω i) false)
    have sub : Set.range Y ⊆ histories hh S f X j.val z a := by
      rintro _ ⟨i,rfl⟩
      exact Set.mem_range_self _
    exact Panel.pass_iff.mpr ⟨fun _ mem ↦ yes _ (sub mem),
      (fit.width (real hh S f X _ _ _) a Y sub).trans le⟩
  simp [Last.rejected,full]

theorem Grouped.rare (ok : Grouped hh S f X r L depth)
    (price : PolyBound (fun z ↦ localPrice (q z) (L z) (depth z))) :
    Last.Rare hh S f r X := by
  obtain ⟨i,large⟩ := VCD.dominates price
  refine ⟨i,fun d ↦ ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩⟩
  have good (j : Fin (Private.count r z)) := ok.universal (z := z)
    (cap_pos (q z+1) hk) (cap_le _ _) j _ (large z)
      (Panel.draws m q (Panel.double (VCD.budget i)) d z)
  simp [magnitude,Last.frequency,Randomize.avg,Cap.amount,good,mean_const (Private.positive r z)]

theorem Grouped.fixed {d : Nat} (ok : Grouped hh S f X r L (fun _ ↦ d))
    (pq : PolyBound q) (pL : PolyBound L) : Last.Rare hh S f r X :=
  ok.rare (local_poly pq pL d)

end Causal
end Observe.Windows.Cross.Projection

end Proofs.BeeKEM.Security.Live.Agreement
