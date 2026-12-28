module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignSmall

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

noncomputable def threshold (a z k : Nat) := (floorAt a z k).toReal

def Rich (F : Score m) (q : Nat → Nat) : Prop :=
  ∀ d, ∃ a : Nat, ∀ (R : Nat) (D : Library m q) (u : Test m q), Covers D u →
    ∀ l : Nat, ∃ z ≥ l, ∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ ∃ i v, Tall F D u R d (threshold a) z k i v

theorem rich (pm : PolyBound m) (pq : PolyBound q) (no : ¬ Bounded F q) : Rich F q := by
  rw [Bounded] at no
  push Not at no
  obtain ⟨a,notLight⟩ := no
  intro d
  obtain ⟨n,l,h⟩ := scale_poly pm pq d
  refine ⟨a+n,fun R D u C j ↦ ?_⟩
  by_contra! bad
  apply notLight
  refine ⟨D,u,R,d,threshold (a+n),max j l,C,fun _ _ ↦ ENNReal.toReal_nonneg,
    fun z hz k pos cap ↦ ⟨bad z (by omega) k pos cap,?_⟩⟩
  have le : (scale m q d z : ℝ≥0∞) ≤ (z : ℝ≥0∞)^n := by exact_mod_cast h z (by omega)
  refine le_trans (mul_le_mul_right (mul_le_mul' le ENNReal.ofReal_toReal_le) _) ?_
  rw [← mul_assoc,← pow_add]
  exact ENNReal.mul_inv_le_one _

theorem Rich.high (yes : Rich F q) (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    ∃ a : Nat, ∀ R b l : Nat, ∃ z ≥ l, ∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧
      ∃ i v, Tall F (book pm pq b) (Many.high m q b) R d (threshold a) z k i v := by
  obtain ⟨a,all⟩ := yes d
  exact ⟨a,fun R b ↦ all R _ _ (book_covers pm pq b)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pb : PolyBound bits)
include pm pq room pb

theorem flex_rich (pr : PolyBound r) (one : Immediate.FlexCheck S m (expanded m q))
    (fast : FlexFast T) (fail : ¬ UniformSmall (flexKI S hh T)) :
    Rich (flexScore hh S T) q :=
  rich pm pq (fun low ↦ fail (flex_small pm pq room pb pr one fast low))

theorem raw_rich (pr : PolyBound r) (one : Immediate.RawCheck S m (expanded m q))
    (fast : RawFast q A) (fail : ¬ UniformSmall (rawKI S hh A q)) :
    Rich (rawScore hh S A q) q :=
  rich pm pq (fun low ↦ fail (raw_small pm pq room pb pr one fast low))

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
