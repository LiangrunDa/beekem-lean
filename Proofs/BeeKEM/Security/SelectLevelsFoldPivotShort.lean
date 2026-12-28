module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotSmall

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

namespace Personal

open Storage.Personal (Expensive)
open Storage (stock)

def heavy (m q : Nat → Nat) : Demands m q := fun d b z k t ↦
  ∀ s : Finset (User (m z)), s.card ≤ b →
    Nat.log 2 z * b < Storage.Personal.bits s k (d z).2.2.1 t ∨ z = 0

theorem heavy_cert (pm : PolyBound m) (pq : PolyBound q) : ByTables (heavy m q) := by
  refine (certified pm pq).weaken ?_
  intro d b z k t _ high s few
  exact or_iff_not_imp_right.mpr fun ne ↦ length_lower high (Nat.pos_of_ne_zero ne) s few

def Short (d : Target.Selectors m q) (b z k : Nat) (t : Transcript (User (m z))) :=
  ∃ s : Finset (User (m z)), s.card ≤ b ∧
    Storage.Personal.bits s k (d z).2.2.1 t ≤ Nat.log 2 z * b

theorem exclusive (pos : 0 < z) (ok : Short d b z k t) : ¬ heavy m q d b z k t := by
  obtain ⟨s,few,low⟩ := ok
  exact fun high ↦ low.not_gt ((high s few).resolve_right pos.ne')

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq room in
theorem flex_short (one : Immediate.FlexCheck S m (expanded m q))
    (T : FlexCase P bits m q) (r l : Nat)
    (small : ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ bit ω,
      let t := Endpoint.run
        (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
        (fun x ↦ flexPlayer T.player 0 z (Derived.tags x)) k bit ω
      Screen.Accept k (T.d z).2.2.1.val t → Short T.d r z k t) :
    UniformSmall (flexKI S hh T.player) := by
  refine Forcing.flex_small pm pq room (heavy_cert pm pq) one T ?_
  intro a
  refine ⟨r,max 1 l,fun z hz k pos ↦ ?_⟩
  have zero : flexMass hh S T (outside (heavy m q) T.d r) z k = 0 :=
    Replay.event_zero (q := q z) (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) (clipped q z k) (flexPlayer T.player 0 z) (S.S z)
      (outside (heavy m q) T.d r z (clipped q z k)) (fun bit ω yes ↦
        exclusive (by omega) (small z (by omega) _ (clipped_pos q z pos) (clipped_le q z k)
          bit ω yes.1.1) yes.2)
  have le := (flex_compares hh S T (outside (heavy m q) T.d r) z k).2
  simp only [zero,Registration.active,ite_self,add_zero] at le
  rw [nonpos_iff_eq_zero.mp le,mul_zero]
  exact bot_le

include pm pq room in
theorem raw_short (one : Immediate.RawCheck S m (expanded m q))
    (A : RawCase P bits m q) (r l : Nat)
    (small : ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ bit ω,
      let t := Endpoint.run
        (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
        (fun _ ↦ rawPlayer q A.player 0 z) k bit ω
      Screen.Accept k (A.d z).2.2.1.val t → Short A.d r z k t) :
    UniformSmall (rawKI S hh A.player q) := by
  refine Forcing.raw_small pm pq room (heavy_cert pm pq) one A ?_
  intro a
  refine ⟨r,max 1 l,fun z hz k pos ↦ ?_⟩
  have zero : rawMass hh S A (outside (heavy m q) A.d r) z k = 0 :=
    Replay.event_zero (q := q z) (hh z) (S.K z) (S.e z)
      Data.unchanged (clipped q z k) (fun _ ↦ rawPlayer q A.player 0 z) (S.S z)
      (outside (heavy m q) A.d r z (clipped q z k)) (fun bit ω yes ↦
        exclusive (by omega) (small z (by omega) _ (clipped_pos q z pos) (clipped_le q z k)
          bit ω yes.1.1) yes.2)
  have le := (raw_compares hh S A (outside (heavy m q) A.d r) z k).2
  simp only [zero,Registration.active,ite_self,add_zero] at le
  rw [nonpos_iff_eq_zero.mp le,mul_zero]
  exact bot_le

end Personal

end Forcing

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
