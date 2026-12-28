module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotTall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

namespace Forcing

open Limit (Demands)
open Replay (RealLog)
open Attention (Law)

variable {p v : Demands m q} {t : Transcript (User (m z))}

def outside (p : Demands m q) (d : Target.Selectors m q) (b : Nat) : PublicEvent m :=
  fun z k t ↦ far d b z k t ∧ p d b z k t

theorem sub (C : ByTables p) (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q) (b : Nat) :
    RealSub q (residual C W d pq b) (outside p d b) :=
  fun _ _ _ cap _ run ↦ forced C W d pq b cap run

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem flex_weight (T : FlexCase P bits m q) {e u : PublicEvent m}
    (incl : RealSub q e u) (pos : 1 ≤ k) :
    magnitude (flexEvent hh S T e) z (clipped q z k) ≤
      Attention.mass q (flexLaw hh S T) u z k := by
  refine le_trans ?_ (incl.flex_weight T (hh := hh) (S := S) (clipped_pos q z pos) (clipped_le q z k))
  refine le_trans ?_ (flex_compares hh S T e z k).1
  by_cases zero : bits z = 0
  · simp only [magnitude,flexEvent,Replay.diff_empty _ _ _ _ _ _ _ _ zero,abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le
  simp only [Registration.active,ite_eq_right zero]
  exact Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
    (e z (clipped q z k))

theorem raw_weight (A : RawCase P bits m q) {e u : PublicEvent m}
    (incl : RealSub q e u) (pos : 1 ≤ k) :
    magnitude (rawEvent hh S A e) z (clipped q z k) ≤
      Attention.mass q (rawLaw hh S A) u z k := by
  refine le_trans ?_ (incl.raw_weight A (hh := hh) (S := S) (clipped_pos q z pos) (clipped_le q z k))
  refine le_trans ?_ (raw_compares hh S A e z k).1
  by_cases zero : bits z = 0
  · simp only [magnitude,rawEvent,Replay.diff_empty _ _ _ _ _ _ _ _ zero,abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le
  simp only [Registration.active,ite_eq_right zero]
  exact Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
    (e z (clipped q z k))

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
