module

public import Proofs.BeeKEM.Security.SelectLevelsCollectLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace Stored

def doubled (q : Nat → Nat) := fun z ↦ 2 * q z + 1

theorem longer (q : Nat → Nat) (z : Nat) : q z ≤ doubled q z := by
  unfold doubled
  omega

theorem space (q : Nat → Nat) (z : Nat) : 2 * (q z + 1) ≤ doubled q z + 1 := by
  unfold doubled
  omega

theorem poly (pq : PolyBound q) : PolyBound (doubled q) :=
  ((PolyBound.const 2).mul pq).add (PolyBound.const 1)

def one (q : Nat → Nat) : Schedule q :=
  ⟨fun _ ↦ 1,fun _ ↦ le_rfl,fun _ ↦ by omega⟩

def longerWindow (w : Schedule q) : Schedule (doubled q) :=
  ⟨w.win,w.pos,fun z ↦ (w.cap z).trans (Nat.add_le_add_right (longer q z) _)⟩

def index (c : Distinct.Rank q) : Distinct.Rank (doubled q) :=
  fun z ↦ Collect.slot (longer q z) (c z)

abbrev Memory (P : Nat → Suite) (m : Nat → Nat) (σ : Nat → Type) :=
  fun z ↦ Collect.State (User (m z)) (P z) (σ z)

variable {r : Nat → Nat} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (fill : ∀ z, (P z).SK) (w : Schedule q) (c : Distinct.Rank q)

def expand (T : Tagged P bits m q σ r) : Tagged P bits m (doubled q) (Memory P m σ) r :=
  fun z j ↦ ⟨Collect.tagged (fill z) ((c z).val+1) (w.win z) (longer q z) (T z j).value,
    (T z j).steps+4⟩

def extend (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P m σ) r :=
  fun z j ↦ ⟨Collect.machine (fill z) ((c z).val+1) (w.win z) (A z j).value (q z+1),
    (A z j).steps+4⟩

theorem flex_expand (i z : Nat) :
    flexPlayer (expand fill w c T) i z = fun ids ↦
      Veil.limit (Narrow.top _ (w.win z)) (Collect.collect (fill z) ((c z).val+1)
        (flexPlayer T i z (ids ∘ Collect.slot (longer q z)))) :=
  funext fun ids ↦ Collect.select _ _ _ _ (fix T i z) (space q z) ids

theorem raw_extend (i z : Nat) :
    rawPlayer (doubled q) (extend fill w c A) i z =
      Veil.limit (Narrow.top _ (w.win z)) (Collect.collect (fill z) ((c z).val+1)
        (rawPlayer q A i z)) :=
  Collect.realizes _ _ _ (fix A i z) (q z+1) _ (space q z)

end Stored

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
