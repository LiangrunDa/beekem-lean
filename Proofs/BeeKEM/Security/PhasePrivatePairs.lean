module

public import Proofs.BeeKEM.Security.PhasePrivateTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open Learning Learning.Joint Learning.Joint.Meter
open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Teach (Plan Plans)
open Teach.Meter (Code Codes Fast)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (Generator TapeCode Primitive every_valid)
open Lottery.AddressSampler (finite)
open scoped ENNReal

variable {bits m q N w t : Nat → Nat} {F : Nat → Logs bits m q N w}

def FastPairs (V : ∀ i, PairCode (F i)) : Prop :=
  ∃ p, PolyBound p ∧ ∀ i z k, 1 ≤ k → ∀ d j,
    ((V i).draw z k d j).steps ≤ p z ∧ Sized (q z) (F i z k d j)

theorem gather_fast (V : ∀ i, PairCode (F i)) (pw : ∀ z, 0 < w z) (pt : PolyBound t)
    (ok : FastPairs V) :
    ∃ p, PolyBound p ∧ ∀ i z k, 1 ≤ k → ∀ d s,
      ((V i).gather pw t z k d s).steps ≤ p z ∧
        ∀ j, Sized (q z) (((V i).gather pw t z k d s).value j) := by
  obtain ⟨p,pp,fee⟩ := ok
  refine ⟨_,Generator.array_poly pt pp,?_⟩
  intro i z k hk d s
  rw [PairCode.gather_value]
  refine ⟨?_,fun j ↦ (fee i z k hk d _).2⟩
  exact Generator.array_steps ((V i).once pw z k d) (Equiv.refl (Fin (t z)))
    (fun j ↦ (fee i z k hk d j).1) s

variable {P : Nat → Suite} {σ : Nat → Type} {h : Nat → Nat}
    {J : Cuts q N} {X : Drawers P m q h w}

variable (D : Schedules J) (hh : ∀ z, 0 < h z)
    (fill : ∀ z, (P z).SK) (g : ∀ z, MapKey (P z) (bits z))
    (pad : ∀ z, Bits (bits z)) (A : Nat → DerivedCode P bits m q σ) (V : TapeCode X)
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (valid : ∀ z i, Valid (K z) (X z i))
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (go : ∀ z, Wide.Select.Matches (g z) (e z) (f z))

theorem simulate_fast (pb : PolyBound bits) (pn : Short N)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (cheap : V.Fast) (actor : ∃ u, PolyBound u ∧ ∀ i, FlexPrice u (A i)) (load : Timely D) :
    FastPairs (fun i ↦ simulate D hh fill g pad (A i) V valid room go) := by
  obtain ⟨p,pp,cost⟩ := cheap
  obtain ⟨u,pu,fee⟩ := actor
  obtain ⟨b,pl,tariff⟩ := load
  refine ⟨_,trial_poly pb pn pm pq ph pp pu pl,?_⟩
  intro i z k _ d j
  let T := simulate D hh fill g pad (A i) V valid room go
  exact ⟨trial_steps _ _ _ _ _ _ _ _ _ _ (cost z) (fee i z) (tariff z),
    (congrArg (Sized (q z)) (T.correct z k d j)).mp
      (trial_log (D z) (hh z) (fill z) (g z) (pad z) (A i z) (V.draw z) k d j)⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
