module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackWindows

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

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

variable {H : Exempt m} {X : Trial m q N d}

def Criterion (F : Score m) (q : Nat → Nat) :=
  ∀ a : Nat, ∃ (D : Library m q) (u : Test m q) (R d : Nat) (H : Exempt m),
    Covers D u ∧ (∀ z, (H z).card ≤ R) ∧
      ∀ X : Trial m q (width D R d) d, Fits X H u →
        ∃ l : Nat, ∀ z ≥ l,
          (z : ℝ≥0∞)^a * (scale m q d z * ENNReal.ofReal (rate X F z)) ≤ 1

theorem Criterion.bounded (pass : Criterion F q) (add : ∀ z k, Additive (F z k)) :
    Bounded F q := by
  intro a
  obtain ⟨D,u,R,d,H,C,size,low⟩ := pass a
  obtain ⟨X,ok,stop⟩ := select F add D u R d H size
  obtain ⟨l,good⟩ := low X ok
  exact ⟨D,u,R,d,fun z _ ↦ rate X F z,l,C,fun _ _ ↦ nn,
    fun z hz k pos cap ↦ ⟨stop z k pos cap,good z hz⟩⟩

theorem Small.criterion (small : Small F H u (width D R d) d) (pm : PolyBound m)
    (pq : PolyBound q) (C : Covers D u) (size : ∀ z, (H z).card ≤ R) : Criterion F q :=
  fun a ↦ ⟨D,u,R,d,H,C,size,fun X ok ↦
    (small X ok).mul_poly (scale_poly pm pq d) a⟩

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

theorem flex_small (pr : PolyBound r) (one : Immediate.FlexCheck S m (expanded m q))
    (fast : FlexFast T) (pass : Criterion (flexScore hh S T) q) :
    UniformSmall (flexKI S hh T) :=
  Signed.flex_small pm pq room pb pr one fast (pass.bounded (flex_add hh S T))

theorem raw_small (pr : PolyBound r) (one : Immediate.RawCheck S m (expanded m q))
    (fast : RawFast q A) (pass : Criterion (rawScore hh S A q) q) :
    UniformSmall (rawKI S hh A q) :=
  Signed.raw_small pm pq room pb pr one fast (pass.bounded (raw_add hh S A q))

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
