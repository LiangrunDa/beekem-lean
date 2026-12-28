module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open SingleChallenge
open HeldOut (Trace)
open Polar.Stagger (Local Routes field fields programs)
open LocalCycles (Row Reached base history)
open Phase.Auto (Cuts)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Varying (height)
open Oracle
open Sampling.Roster (bucket Scored)
open Polar.Stagger.Roster (schedule)
open FixedCoins (Adequate)
open Wide.Select.Meter (Actor)
open Growing.All (People)
open Polar.Stagger (rawPlayer flexPlayer)

section

variable {m q k B lo hi : Nat} {x y : Trace m}

def Listed (B q k : Nat) (pool : Set (Trace m)) : Prop :=
  ∃ c : Fin B → Nat, ∀ x ∈ pool, Scored q k x ∧ ∃ i, bucket x = c i

theorem Listed.feasible {pool : Set (Trace m)} (cover : Listed B q k pool) :
    Feasible (field m q) k B pool := by
  obtain ⟨c,h⟩ := cover
  have mem (a : pool) := (h a a.2).2
  choose tag ok using mem
  refine feasible_iff.mpr ⟨tag,fun a b edge same ↦ ?_⟩
  have ne := (h a a.2).1.separate (h b b.2).1 edge
  exact ne ((ok a).trans ((congrArg c same).trans (ok b).symm))

theorem bucket_hide (cap : Captures lo hi 0 k [] x y) :
    bucket (Public.visible y) = bucket x := by
  change bucket y = _
  rw [bucket,bucket,cap.2.1,←window,Roster.adds_window]

end

variable {P : Nat → Suite} {bits m q h N : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Derived.Actors P bits m q} {B : Nat}

def Cover (B : Nat) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∃ c : Fin B → Nat, ∀ tag w ω,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let x := (D.derived (f z)).game.run (X z tag) k w ω
    Game.Accept k true x → Scored (q z) k x ∧ ∃ i, bucket x = c i

theorem Cover.full (ok : Cover B hh K e f X) :
    Full J hh K e f X (fields bits m q N) (fun _ ↦ B) := by
  intro z k hk u
  obtain ⟨c,below⟩ := ok z k hk
  refine Listed.feasible ⟨c,?_⟩
  rintro _ ⟨win,ω,b,rfl⟩
  let i := (ticket (bits z) (N z) (q z+1) u).1
  let p := truncate (((J z).ord i).trans ((J z).le i)) (ticket (bits z) (N z) (q z+1) u).2
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  have cap := game_capture D (f z) (X z (Derived.tags ω.1)) k p b ((J z).ord i) ω
  obtain ⟨valid,j,atJ⟩ := below _ _ _ (cap.score.mp win)
  exact ⟨(valid.hide cap).visible,j,(bucket_hide cap).trans atJ⟩

abbrev software (bits : Nat → Nat) {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :=
  FixedCoins.exactEnd (programs bits m q (fun _ ↦ 1))
    pm pq (PolyBound.const 2) (Polar.Stagger.ready pm pq)

theorem stable (pm : PolyBound m) (pq : PolyBound q) (i d : Nat) :
    RandomBits.SameTraining (software bits pm pq i d).plan (Polar.Stagger.Roster.one q) P h :=
  RandomBits.exact_training (F := fields bits m q (fun _ ↦ 1)) (fun _ _ ↦ rfl) i d

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {S : ∀ z, Sources (P z) Unit}

theorem Cover.adequate (ok : Cover (B+2) hh K e f X) (pm : PolyBound m) (pq : PolyBound q) :
    Adequate (software bits pm pq) (Polar.Stagger.Roster.one q) hh K e S f X :=
  FixedCoins.of_supported _ pm pq _ (Polar.Stagger.ready pm pq)
    Teach.no_exceptions ok.full.supported

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
