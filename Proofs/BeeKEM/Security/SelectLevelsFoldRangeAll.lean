module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideAll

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

abbrev Test (m q : Nat → Nat) :=
  ∀ z : Nat, Nat → Slot (q z) → Transcript (User (m z)) → Prop

def Covers (D : Library m q) (p : Test m q) : Prop :=
  ∀ ⦃z k⦄, k ≤ q z+2 → ∀ ⦃t : Transcript (User (m z))⦄, Timing.Actual t.dag t.log →
    ∀ ⦃i : Slot (q z)⦄, Screen.Accept k i.val t → ¬ p z k i t →
      ∃ a, Storage.Matches (D.entry z a) k i t

def someSlot (p : Test m q) : PublicEvent m := fun z k t ↦
  ∃ i : Slot (q z), Screen.Accept k i.val t ∧ p z k i t

variable {p : Test m q}

theorem Covers.missed (good : Covers D p) (cap : k ≤ q z+2)
    (log : Timing.Actual t.dag t.log) (yes : excluded D z k t) :
    someSlot p z k t := by
  obtain ⟨hit,no⟩ := yes
  by_contra bad
  apply no
  exact fun j mark ↦ good cap log ⟨hit,mark⟩ fun prior ↦ bad ⟨j,⟨hit,mark⟩,prior⟩

def selector (m : Nat → Nat) {z : Nat} (i : Slot (q z)) : Target.Selectors m q :=
  fun l ↦ (0,0,if e : z = l then e ▸ i else 0,0)

theorem at_selector : (selector (q := q) m i z).2.2.1 = i := by
  simp [selector]

noncomputable def collect (D : Limit.Trials m q) (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (b : Nat) : Library m q :=
  (D.library pm pq pL).extend (fun _ ↦ b) (Storage.width_poly pm pq b)

theorem collect_covers (D : Limit.Trials m q) (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (b : Nat)
    (ready : ∀ ⦃z k⦄, k ≤ q z+2 → ∀ ⦃t : Transcript (User (m z))⦄, Timing.Actual t.dag t.log →
      ∀ ⦃i : Slot (q z)⦄, Screen.Accept k i.val t → ¬ p z k i t →
        Storage.Sampling.dense (D.table z k) (Storage.Sampling.order k i t) (L z) b) :
    Covers (collect D pm pq pL b) p := by
  intro z k cap t log i hit no
  let d := selector (q := q) m i
  have eq : (d z).2.2.1 = i := at_selector
  have live : D.Frequent d (L z) b z k t := by
    rw [D.dense_iff,eq]
    exact ready cap log hit no
  obtain ⟨j,hj⟩ := D.covers pm pq pL cap live
  rw [Near,eq] at hj
  exact (Storage.product_iff _ log hit).mpr ⟨j,hj⟩

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
