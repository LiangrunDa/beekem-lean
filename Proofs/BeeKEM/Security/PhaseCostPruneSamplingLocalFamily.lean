module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalScores

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)

variable {P : Nat → Suite} {bits m q h N : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Derived.Actors P bits m q}

def fields (m q : Nat → Nat) := fun z ↦ Feature.Recovery.width (m z) (q z)

def classes (m : Nat → Nat) := fun z ↦ m z+1

def rules (bits m q N : Nat → Nat) : Shard.Rules bits m q N (classes m) (fields m q) :=
  fun z _ _ ↦ rule (m z) (q z)

def pool (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) (z k : Nat) : Set (Trace (m z)) :=
  Joint.scored k (Joint.run k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (X z))

def Split (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) : Prop :=
  ∃ r, ∀ z k, 1 ≤ k → Shard.Buckets (rule (m z) (q z)) k (r+2) (pool hh K e f X z k)

def Local (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) : Prop :=
  ∃ r, ∀ z k, 1 ≤ k → ∃ R : Menu (m z) (r+2), ∀ t ∈ pool hh K e f X z k,
    ∃ i, Renew.Trace (R (grade t) i) t.dag t.log

variable (lim : ∀ z tags, Game.QueryBound (X z tags) (q z+1))
include lim

theorem Local.split (ok : Local hh K e f X) : Split hh K e f X := by
  obtain ⟨r,ok⟩ := ok
  refine ⟨r,fun z k hk ↦ ?_⟩
  obtain ⟨R,good⟩ := ok z k hk
  apply buckets R
  intro t ht
  obtain ⟨i,pass⟩ := good t ht
  obtain ⟨win,ω,b,rfl⟩ := ht
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let A := X z (Derived.tags ω.1)
  exact Meets.of_trace (a := i) (lim z _ |>.length (D.derived (f z)).game k (fun _ ↦ b) ω)
    (Pack.serial_derived D (f z) A k (fun _ ↦ b) ω)
    (Timing.actual_derived D k ω (fun _ ↦ b) A (f z)) win.1 pass

theorem split_iff :
    Split hh K e f X ↔ ∃ r, Shard.Full (Polar.Stagger.Roster.one q) hh K e f X (rules bits m q (fun _ ↦ 1)) r := by
  constructor
  · rintro ⟨r,ok⟩
    refine ⟨r,fun z k hk d ↦ ?_⟩
    rw [Joint.outputs,scored_eq _ _ (lim z)]
    exact ok z k hk
  rintro ⟨r,ok⟩
  refine ⟨r,fun z k hk ↦ ?_⟩
  have cap := ok z k hk ⟨0,((Polar.Stagger.Roster.one q z).nonempty (bits z))⟩
  rw [Joint.outputs,scored_eq _ _ (lim z)] at cap
  exact cap

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {S : ∀ z, Sources (P z) Unit}

theorem Split.covered (ok : Split hh K e f X) :
    Shard.Unary.Covered (Polar.Stagger.Roster.one q) hh K e S f X (rules bits m q (fun _ ↦ 1)) := by
  obtain ⟨r,h⟩ := (split_iff lim).mp ok
  exact Shard.Unary.covered h

theorem Local.covered (ok : Local hh K e f X) :
    Shard.Unary.Covered (Polar.Stagger.Roster.one q) hh K e S f X (rules bits m q (fun _ ↦ 1)) :=
  (ok.split lim).covered lim

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
