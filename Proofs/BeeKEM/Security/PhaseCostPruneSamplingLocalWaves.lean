module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalWaveExact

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
open Timing (Checkpoint Suffix Through EntryLog)
open Pack.Feature.Recovery (since)
open Pack (beforeRow Serial)

abbrev Guide (m B : Nat) := Fin (m+1) → Fin B → Wave m

theorem wave_buckets_iff {m q k B : Nat} {Y : Set (Trace m)}
    (replay : ∀ t ∈ Y, t.log.length ≤ q+1 ∧ Serial 1 t.log) :
    Shard.Buckets (rule m q) k B Y ↔
      ∃ R : Guide m B, ∀ t ∈ Y, ∃ i, (R (grade t) i).Fits q k t := by
  constructor
  · intro ok
    choose D works using ok
    refine ⟨fun g i ↦ Wave.read (D g) i,?_⟩
    intro t ht
    obtain ⟨i,valid⟩ := works (grade t) t ⟨ht,rfl⟩
    exact ⟨i,(Wave.fits_iff_read _ _ (replay t ht).2).mpr valid⟩
  rintro ⟨R,good⟩ g
  refine ⟨Wave.plan q (R g),?_⟩
  rintro t ⟨inside,rfl⟩
  obtain ⟨i,yes⟩ := good t inside
  obtain ⟨len,serial⟩ := replay _ inside
  exact ⟨i,(Wave.fits_iff_plan _ _ len serial).mp yes⟩

variable {P : Nat → Suite} {bits m q h N : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Derived.Actors P bits m q}

def Waves (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) : Prop :=
  ∃ r, ∀ z k, 1 ≤ k → ∃ R : Guide (m z) (r+2), ∀ t ∈ pool hh K e f X z k,
    ∃ i, (R (grade t) i).Fits (q z) k t

theorem Waves.of_seen {r : Nat}
    (ok : ∀ z k, 1 ≤ k → ∃ R : Guide (m z) (r+2), ∀ t ∈ pool hh K e f X z k,
      ∃ i, (R (grade t) i).Needed (q z) t ∧ (R (grade t) i).Seen (q z) t) :
    Waves hh K e f X := by
  refine ⟨r,fun z k hk ↦ ?_⟩
  obtain ⟨R,works⟩ := ok z k hk
  refine ⟨R,?_⟩
  intro t ht
  obtain ⟨i,need,seen⟩ := works t ht
  obtain ⟨win,ω,b,rfl⟩ := ht
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let A := X z (Derived.tags ω.1)
  exact ⟨i,need,seen.rotated
    (Timing.real_log_derived D k ω (fun _ ↦ b) A (f z)).toEntryLog win.1⟩

variable (lim : ∀ z tags, Game.QueryBound (X z tags) (q z+1))
include lim

theorem split_iff_waves : Split hh K e f X ↔ Waves hh K e f X := by
  have replay : ∀ z k, ∀ t ∈ pool hh K e f X z k, t.log.length ≤ q z+1 ∧ Serial 1 t.log := by
    rintro z k _ ⟨_,ω,b,rfl⟩
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let A := X z (Derived.tags ω.1)
    exact ⟨(lim z _).length (D.derived (f z)).game k (fun _ ↦ b) ω,
      Pack.serial_derived D (f z) A k (fun _ ↦ b) ω⟩
  exact exists_congr fun _ ↦ forall_congr' fun z ↦ forall_congr' fun k ↦
    forall_congr' fun _ ↦ wave_buckets_iff (replay z k)

theorem Waves.split (ok : Waves hh K e f X) : Split hh K e f X :=
  (split_iff_waves lim).mpr ok

theorem Local.waves (ok : Local hh K e f X) : Waves hh K e f X :=
  (split_iff_waves lim).mp (ok.split lim)

theorem waves_iff_full :
    Waves hh K e f X ↔ ∃ r, Shard.Full (Polar.Stagger.Roster.one q) hh K e f X
      (rules bits m q (fun _ ↦ 1)) r :=
  (split_iff_waves lim).symm.trans (split_iff lim)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
