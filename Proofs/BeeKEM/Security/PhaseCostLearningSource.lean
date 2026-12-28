module

public import Proofs.BeeKEM.Security.PhaseCostLearningTrial
public import Proofs.BeeKEM.Security.PhaseLearningSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice)
open Lottery.AddressSampler (finite)
open scoped ENNReal

section

variable {P : Suite} {m q h w : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {X : Fin w → Draw P m q h} {K : Keys P} {S : Sources P Unit}

theorem every_valid (v : Two.Consistent S K)
    (source : MeasurePreserving X (finite (Fin w)) (draws S m q h)) (i : Fin w) :
    Valid K (X i) := by
  have almost := source.quasiMeasurePreserving.ae (Wide.valid S m q h v)
  exact ae_iff_of_countable.mp almost i (by simp [finite])

end

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N w : Nat → Nat}
    {J : Cuts q N} {X : Drawers P m q h w}

structure TapeCode (X : Drawers P m q h w) where
  draw : ∀ z, Fin (w z) → Tick (Draw (P z) (m z) (q z) (h z))
  correct : ∀ z i, (draw z i).value = X z i

def TapeCode.Fast (V : TapeCode X) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z i, (V.draw z i).steps ≤ p z

variable (D : Schedules J) (hh : ∀ z, 0 < h z)
    (fill : ∀ z, (P z).SK) (g : ∀ z, MapKey (P z) (bits z))
    (pad : ∀ z, Bits (bits z)) (A : DerivedCode P bits m q σ) (V : TapeCode X)
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (valid : ∀ z i, Valid (K z) (X z i))
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (go : ∀ z, Wide.Select.Matches (g z) (e z) (f z))

def simulate : TraceCode (records J hh K e f (Actor.tagged A) X) where
  draw z k d i := trial (D z) (hh z) (fill z) (g z) (pad z) (A z) (V.draw z) k d i
  correct z k d i := by
    have legit : ∀ j, Valid (K z) (V.draw z j).value := by
      intro j
      rw [V.correct]
      exact valid z j
    refine (trial_value (D z) (hh z) (fill z) (g z) (pad z) (A z) (V.draw z) k d i
      legit (room z) (go z)).trans ?_
    simp only [V.correct]
    rfl

theorem simulate_fast (pb : PolyBound bits) (pn : Short N)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (cheap : V.Fast) (actor : ∃ u, PolyBound u ∧ FlexPrice u A) (load : Timely D) :
    (simulate D hh fill g pad A V valid room go).price := by
  obtain ⟨p,pp,cost⟩ := cheap
  obtain ⟨u,pu,fee⟩ := actor
  obtain ⟨b,pl,tariff⟩ := load
  let T := simulate D hh fill g pad A V valid room go
  refine ⟨_,trial_poly pb pn pm pq ph pp pu pl,?_⟩
  intro z k _ d i
  rw [← T.correct z k d i]
  exact ⟨trial_steps _ _ _ _ _ _ _ _ _ _ (cost z) (fee z) (tariff z),
    trial_log _ _ _ _ _ _ _ _ _ _⟩

theorem width_short (pb : PolyBound bits) (pq : PolyBound q) (sw : Short w) :
    Short (widthOf bits q w) := Phase.Meter.seed_short pb sw (pq.add (PolyBound.const 1))

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
