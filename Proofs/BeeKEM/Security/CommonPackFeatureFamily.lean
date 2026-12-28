module

public import Proofs.BeeKEM.Security.CommonPackFeatureCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Pack.Meter (Routines Timed Bundle Slicer AccessFast)

variable {α : Nat → Nat → Type} {m q B W : Nat → Nat}

structure Family (α : Nat → Nat → Type) (m q B W : Nat → Nat) where
  pos : ∀ z, 0 < B z
  trace : ∀ z k, α z k → Transcript (User (m z))
  group : ∀ z k, α z k → Fin (B z)
  get : ∀ z, Nat → Feature (m z) (q z) (W z)
  use : Compile.Schedule m

namespace Family

variable (F : Family α m q B W)

def jobs : Labeling.Family α m q B W where
  pos := F.pos
  data z k := (F.get z k).data (F.trace z k) (F.group z k) (F.use z k)
  causal z k := (F.get z k).causal
  book z _ := book (m z) (q z) (B z) (W z)
  listed z k := (F.get z k).listed _ _ _

abbrev Programs := ∀ z k, Program (F.get z k)

def Fast (V : F.Programs) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (V z k).Within (p z)

variable (R : F.jobs.Samples)

def table (z k : Nat) : Table (m z) (q z) (B z) (W z) :=
  tabulate (W z) (R.schedule.table z k)

def schedule : Online.Schedule m q B :=
  ⟨F.pos,fun z k ↦ (F.table R z k).online (F.get z k),fun _ _ ↦ throughRow,
    fun _ _ ↦ causal_through,F.use⟩

def routines (V : F.Programs) : Routines (F.schedule R).table :=
  fun z k ↦ (F.table R z k).routine (V z k)

theorem timed {V : F.Programs} (fast : F.Fast V) : Timed (F.routines R V) := by
  obtain ⟨p,poly,cost⟩ := fast
  exact ⟨_,poly.add (PolyBound.const 6),fun z k hk ↦
    (F.table R z k).within (V z k) (cost z k hk)⟩

def bundle (V : F.Programs) (U : Compile.Readers F.use) : Bundle (F.schedule R) :=
  ⟨F.routines R V,fun _ _ ↦ Slicer.through,U⟩

theorem cheap (pq : PolyBound q) {V : F.Programs} {U : Compile.Readers F.use}
    (fast : F.Fast V) (access : AccessFast U) : (F.bundle R V U).Cheap :=
  ⟨F.timed R fast,⟨_,Slicer.price_poly pq,fun _ _ _ ↦ Slicer.through_within⟩,access⟩

theorem qualifies (z k : Nat) (t : Transcript (User (m z))) :
    (F.schedule R).Qualifies z k t ↔ R.schedule.Qualifies z k t := by
  change (∃ i, ValidMask (F.use z k) k t
    ((((tabulate _ (R.schedule.table z k)).online (F.get z k)).planWith throughRow).selected i t))
    ↔ _
  rw [plan_eq]
  rfl

variable {P : Nat → Suite} {bits h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (S : ∀ z, Sources (P z) Unit)

theorem covered (ok : R.Checked) (v : Dual.Consistent K S) (all : F.jobs.Contains hh K e f A) :
    (F.schedule R).Covered hh K e S f A := by
  simpa only [Online.Schedule.Covered,F.qualifies R] using R.covered hh K e f A S ok v all

theorem rare (ok : R.Checked) (small : F.jobs.Exceptions hh K e f A S) :
    (F.schedule R).Rare hh K e S f A := by
  simpa only [Online.Schedule.Rare,F.qualifies R] using R.rare hh K e f A S ok small

end Family
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
