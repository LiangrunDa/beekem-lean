module

public import Proofs.BeeKEM.Security.SelectLevelsRobust

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Varying (poly_height)
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits) (p : Grouping m q)
    (T : FlexCase P bits m q) (A : RawCase P bits m q)

def flexRobust (z k : Nat) :=
  Groups.Robust (p.part z k) (hh z) (S.K z) (S.e z) k
    (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) (Varying.positive q z)
    (fun names op y ↦ S.enc z ((P z).share (names (Repeated.slot (q z) op)) (S.decode z y)))

def rawRobust (z k : Nat) :=
  Groups.Robust (p.part z k) (hh z) (S.K z) (S.e z) k
    (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) (Varying.positive q z)
    Data.unchanged

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
include room

theorem flex_robust_scan
    (pass : Passes q (flexRobust hh S p T)) :
    Passes q (flexScan (Varying.positive q) S p T) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply flex_all_labels
  refine passes_mono pass (fun z k δ yes ↦ ?_)
  exact (Groups.robust_iff (p.part z k) (hh z) (S.K z) (S.e z) k
    (flexPlayer T.player 0 z) (T.d z).2.2.1 (S.S z) (Varying.positive q z)
    (fun names op y ↦ S.enc z ((P z).share (names (Repeated.slot (q z) op)) (S.decode z y)))
    (S.independent z) (Actor.tagged_limit (fix T.player 0) z) (room z) (enough q z) δ).mp yes

theorem raw_robust_scan
    (pass : Passes q (rawRobust hh S p A)) :
    Passes q (rawScan (Varying.positive q) S p A) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply raw_all_labels
  refine passes_mono pass (fun z k δ yes ↦ ?_)
  exact (Groups.robust_iff (p.part z k) (hh z) (S.K z) (S.e z) k
    (fun _ ↦ rawPlayer q A.player 0 z) (A.d z).2.2.1 (S.S z) (Varying.positive q z)
    Data.unchanged
    (S.independent z) (fun _ ↦ Actor.originals_limit q (fix A.player 0) z) (room z) (enough q z) δ).mp yes

variable {hh S} {reveal : Bool} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (ok : S.Fast) (small : Negligible S.honestError)
include pm pq ok

section

variable {pick : FlexChoice P bits m q}
    (secure : Paper.Menu.Core S q reveal (flexCatalog (Varying.positive q) S pick))
    (pass : ∀ T, Passes q (flexRobust hh S (pick T) T))
include secure pass

theorem flex_robust_test : Target.FlexTest hh S m q :=
  (flex_test_height hh (Varying.positive q) S room (enough q)).mpr
    (flex_scan_test pm pq (poly_height pq) (space q) ok secure
      (fun T ↦ flex_robust_scan hh S (pick T) T room (pass T)))

include ph small in
theorem flex_robust : FlexAll hh S m q :=
  (Target.flex_all pm ok.bits pq ph room small).mpr
    (flex_robust_test room pm pq ok secure pass)

end

section

variable {pick : RawChoice P bits m q}
    (secure : Paper.Menu.Core S q reveal (rawCatalog (Varying.positive q) S pick))
    (extra : SampledRoot (Varying.positive q) S pick)
    (pass : ∀ A, Passes q (rawRobust hh S (pick A) A))
include secure extra pass

theorem raw_robust_test : Target.RawTest hh S m q :=
  (raw_test_height hh (Varying.positive q) S room (enough q)).mpr
    (raw_scan_test pm pq (poly_height pq) (space q) ok secure extra
      (fun A ↦ raw_robust_scan hh S (pick A) A room (pass A)))

include ph small in
theorem raw_robust : RawAll hh S m q :=
  (Target.raw_all pm ok.bits pq ph room small).mpr
    (raw_robust_test room pm pq ok secure extra pass)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
