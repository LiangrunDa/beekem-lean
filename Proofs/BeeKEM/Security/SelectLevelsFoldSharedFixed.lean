module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedCheck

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

namespace Column

open Isolated (near far)
open Cutoff (vote)

namespace Shared

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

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

theorem flex_small (one : Immediate.FlexCheck S m (expanded m q))
    (pass : FlexCheck hh S m q) (C : FlexCase P bits m q) :
    UniformSmall (flexKI S hh C.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  apply finish (q := q) (Disclosure.flex_capped (q := q) hh S C.player)
  intro s a
  obtain ⟨b,_,d,_,R,H,size,low⟩ := pass a
  obtain ⟨E,gates,_,valid,good⟩ := flex_outputs (hh := hh) (S := S) pm pq C (book_covers pm pq b)
    b R d H size (Limit.power b) s (fun z ↦ sign (totalFlex hh S C.player z (s.win z)))
  obtain ⟨l,small⟩ := low C s gates valid
  refine ⟨flexGap hh S C.player (excluded E),
    Many.flex_near pm pq room pb (PolyBound.const 0) one C.fast E,l,fun z hz ↦ ?_⟩
  rw [← (good z).1]
  exact (mul_le_mul_right (good z).2 _).trans (small z hz)

theorem flex_test (one : Immediate.FlexCheck S m (expanded m q)) :
    Target.FlexTest hh S m q ↔ FlexCheck hh S m q := by
  constructor
  · intro all a
    refine ⟨a,le_rfl,a+1,le_rfl,0,fun _ ↦ ∅,by simp,?_⟩
    intro C s gates good
    exact (flex_low pq all C s (fun z ↦ sign (totalFlex hh S C.player z (s.win z))) gates good).mul_poly
      (leaves_poly pm pq (a+1)) a
  intro pass y σ B fast pre
  exact flex_small pm pq room pb one pass ⟨σ,y,B,fast,pre⟩

theorem raw_small (one : Immediate.RawCheck S m (expanded m q))
    (pass : RawCheck hh S m q) (C : RawCase P bits m q) :
    UniformSmall (rawKI S hh C.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  apply finish (q := q) (Disclosure.raw_capped (q := q) hh S C.player)
  intro s a
  obtain ⟨b,_,d,_,R,H,size,low⟩ := pass a
  obtain ⟨E,gates,_,valid,good⟩ := raw_outputs (hh := hh) (S := S) pm pq C (book_covers pm pq b)
    b R d H size (Limit.power b) s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z)))
  obtain ⟨l,small⟩ := low C s gates valid
  refine ⟨rawGap hh S C.player q (excluded E),
    Many.raw_near pm pq room pb (PolyBound.const 0) one C.fast E,l,fun z hz ↦ ?_⟩
  rw [← (good z).1]
  exact (mul_le_mul_right (good z).2 _).trans (small z hz)

theorem raw_test (one : Immediate.RawCheck S m (expanded m q)) :
    Target.RawTest hh S m q ↔ RawCheck hh S m q := by
  constructor
  · intro all a
    refine ⟨a,le_rfl,a+1,le_rfl,0,fun _ ↦ ∅,by simp,?_⟩
    intro C s gates good
    exact (raw_low pq all C s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z))) gates good).mul_poly
      (leaves_poly pm pq (a+1)) a
  intro pass y σ B fast pre
  exact raw_small pm pq room pb one pass ⟨σ,y,B,fast,pre⟩

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
