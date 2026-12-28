module

public import Proofs.BeeKEM.Security.PhasePrivateWindowForecastVary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Counting

open Filtered

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

abbrev Tickets (m q h r : Nat → Nat) (z : Nat) :=
  Fin (count r z) × Fin (widthOf bits q (S.T.width m q h) z)

theorem positive (m q h r : Nat → Nat) (z : Nat) :
    0 < Fintype.card (Tickets S m q h r z) :=
  Training.Panel.pos_pair r bits q (S.T.positive m q h) z

def record (r : Nat → Nat) (z k : Nat) (u : Tickets S m q h r z) : Transcript (User (m z)) :=
  Last.front k (Ordinary.table S hh f (X u.1.val) z k u.2 false)

abbrev Rule (m r : Nat → Nat) :=
  ∀ z, Fin (count r z) → Nat → Transcript (User (m z)) → Bool

variable (test : Rule m r)

def flag (z k : Nat) (u : Tickets S m q h r z) :=
  test z u.1 k (record hh S f X r z k u)

noncomputable def fraction : Amount :=
  Cap.amount q fun z k ↦ Tally.portion (flag hh S f X test z k)

def At (i : Nat) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^i * (Tally.yes (flag hh S f X test z k)).card ≤ Fintype.card (Tickets S m q h r z)

theorem at_iff (i : Nat) :
    Accuracy i (magnitude (fraction hh S f X test)) ↔ At hh S f X test i := by
  simp only [Accuracy,magnitude,fraction,Cap.amount,Risk.numeric _ (positive S m q h r _)]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,fun z hz k hk up ↦ ?_⟩
    exact (show cap (q z+1) k = k from min_eq_left up) ▸ h z hz k hk
  rintro ⟨l,h⟩
  exact ⟨l,fun z hz k hk ↦ h z hz _ (cap_pos _ hk) (cap_le _ _)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (lim : ∀ j z u, Game.QueryBound (X j z u) (q z+1))

include lim

theorem exact_fraction (z k : Nat) :
    let a := clipped q z k
    fraction hh S f X test z k = mean (fun j : Fin (count r z) ↦
      (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | test z j a (Last.front a (Joint.run a (protocol S hh m q z)
          (f z) (X j.val z) ω false)) = true}) := by
  intro a
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  dsimp only [fraction, Cap.amount]
  rw [Risk.portion_two]
  apply congrArg mean
  funext j
  let E := {t : Joint.Pair (m z) | test z j a (Last.front a (t false)) = true}
  let src := S.law.exact m q h S.independent
  exact (Learning.rate_eq _).symm.trans
    (Joint.joint_law a (protocol S hh m q z) (f z) (X j.val z) (src z)
      (lim j.val z) E).symm

end Counting

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
