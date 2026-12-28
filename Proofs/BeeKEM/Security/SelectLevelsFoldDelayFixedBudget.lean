module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayCheck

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Many Many.Trees.Signed.Leaf.Pack Many.Trees.Signed.Leaf.Pack.Column
open Many.Trees.Signed.Leaf.Pack.Column.Shared (sign label Gates flex_family raw_family
  FlexValid RawValid flex_outputs raw_outputs one_side finish leaves_poly)
open Storage.Branch.Cells.Local (leaves)

include pm pq room ok

theorem flex_small (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
    (one : FlexCheck pm pq S)
    (pass : Shared.FlexCheck hh S m q) (C : FlexCase P bits m q) :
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
  refine ⟨flexEvent hh S C (E.missed C.d),
    flex_near pm pq room ok sec one C E,l,fun z hz ↦ ?_⟩
  exact (mul_le_mul_right (good z).2 _).trans (small z hz)

theorem flex_test (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
    (one : FlexCheck pm pq S) :
    Target.FlexTest hh S m q ↔ Shared.FlexCheck hh S m q := by
  constructor
  · intro all a
    refine ⟨a,le_rfl,a+1,le_rfl,0,fun _ ↦ ∅,by simp,?_⟩
    intro C s gates good
    exact (Shared.flex_low pq all C s (fun z ↦ sign (totalFlex hh S C.player z (s.win z))) gates good).mul_poly
      (leaves_poly pm pq (a+1)) a
  intro pass y σ B fast pre
  exact flex_small pm pq room ok sec one pass ⟨σ,y,B,fast,pre⟩

theorem raw_small (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J))
    (one : RawCheck pm pq S)
    (pass : Shared.RawCheck hh S m q) (C : RawCase P bits m q) :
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
  refine ⟨rawEvent hh S C (E.missed C.d),
    raw_near pm pq room ok sec out one C E,l,fun z hz ↦ ?_⟩
  exact (mul_le_mul_right (good z).2 _).trans (small z hz)

theorem raw_test (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J))
    (one : RawCheck pm pq S) :
    Target.RawTest hh S m q ↔ Shared.RawCheck hh S m q := by
  constructor
  · intro all a
    refine ⟨a,le_rfl,a+1,le_rfl,0,fun _ ↦ ∅,by simp,?_⟩
    intro C s gates good
    exact (Shared.raw_low pq all C s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z))) gates good).mul_poly
      (leaves_poly pm pq (a+1)) a
  intro pass y σ B fast pre
  exact raw_small pm pq room ok sec out one pass ⟨σ,y,B,fast,pre⟩

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
