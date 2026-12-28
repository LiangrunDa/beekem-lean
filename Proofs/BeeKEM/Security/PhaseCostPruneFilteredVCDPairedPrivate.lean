module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPairedFamily
public import Proofs.BeeKEM.Security.PhasePrivateCount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

variable {P : Nat → Suite} {bits m q w h r : Nat → Nat}

abbrev SeedPair (r bits m q w : Nat → Nat) (i d z : Nat) :=
  Fin (Private.count r z) × Index bits m q w i d z

def joint (r : Nat → Nat) (Y : Nat → Pairs bits m q w) (i d z k : Nat)
    (s : SeedPair r bits m q w i d z) :=
  report (Y s.1.val) i d z k s.2

noncomputable def average (r : Nat → Nat) (Y : Nat → Pairs bits m q w) (i d : Nat) :=
  Randomize.avg (Private.count r) fun j ↦ price (Y j) i d

def Adequate (r : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∀ d, ∃ i, Accuracy (d+2) (magnitude (average r Y i d))

def Counts (r : Nat → Nat) (Y : Nat → Pairs bits m q w) : Prop :=
  ∀ d, ∃ i l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    z^(d+2) * (Tally.yes (joint r Y i d z k)).card ≤
      Fintype.card (SeedPair r bits m q w i d z)

theorem pos (r bits m q : Nat → Nat) (pw : ∀ z, 0 < w z) (i d z : Nat) :
    0 < Fintype.card (SeedPair r bits m q w i d z) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_pos (Private.positive r z) (pow_pos (width_pos bits q pw z) _)

theorem joint_eq (Y : Nat → Pairs bits m q w) (i d z k : Nat) :
    average r Y i d z k = Tally.portion (joint r Y i d z (cap (q z+1) k)) := by
  rw [Private.portion_prod]
  rfl

theorem counts_iff (pw : ∀ z, 0 < w z) {Y : Nat → Pairs bits m q w} :
    Counts r Y ↔ Adequate r Y := by
  simp only [Counts,Adequate,Accuracy,magnitude,joint_eq,Risk.numeric _ (pos r bits m q pw _ _ _)]
  constructor
  · intro yes d
    obtain ⟨i,l,h⟩ := yes d
    exact ⟨i,l,fun z hz k hk ↦ h z hz _ (cap_pos _ hk) (cap_le _ _)⟩
  intro yes d
  obtain ⟨i,l,h⟩ := yes d
  refine ⟨i,l,fun z hz k hk up ↦ ?_⟩
  simpa only [cap,min_eq_left up] using h z hz k hk
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Drawers P m q h w}
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (J : Cuts q (fun _ ↦ 1)) (pw : ∀ z, 0 < w z) (src : HeldOut.Exact X S)

    {A : Nat → Derived.Actors P bits m q}
    (lim : ∀ j z t, Game.QueryBound (A j z t) (q z+1))

include lim src

theorem accuracy (i d : Nat)
    (ok : Accuracy (d+2) (magnitude (average r (fun j ↦ runs hh K e f (A j) X) i d))) :
    Accuracy d (magnitude (fun z k ↦ Randomize.avg (Private.count r) (fun j ↦
      Prune.remainder J hh K e S f (A j) (Filtered.plans (directory bits m q i d)) X pw
        (length m q i d)) z k -
      Randomize.avg (Private.count r) (fun j ↦ outsideScore J hh K e S f (A j)) z k)) := by
  refine ((ok.add (BatchFit.tail.accuracy _)).add (inverse d)).mono ?_
  intro z k _
  simp only [Randomize.avg,Filtered.mean_subtract,magnitude]
  refine (ENNReal.ofReal_le_ofReal (mean_abs_le
    (fun j : Fin (Private.count r z) ↦ estimate J pw src (lim j.val) i d z k))).trans ?_
  rw [Common.Sample.mean_add,Common.Sample.mean_add,mean_const (Private.positive r z),
    mean_const (Private.positive r z)]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl)

theorem Adequate.close {a : Amount}
    (ok : Adequate r (fun j ↦ runs hh K e f (A j) X))
    (primitive : ∀ i d, Residual.Close a (Randomize.avg (Private.count r) (fun j ↦
      Prune.remainder J hh K e S f (A j) (Filtered.plans (directory bits m q i d)) X pw
        (length m q i d)))) :
    Residual.Close a (Randomize.avg (Private.count r) (fun j ↦ outsideScore J hh K e S f (A j))) := by
  apply Filtered.compare
  intro d
  obtain ⟨i,y⟩ := ok d
  exact ⟨_,accuracy J pw src lim i d y,primitive i d⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Paired
