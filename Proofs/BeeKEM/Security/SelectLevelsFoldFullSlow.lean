module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFullEvents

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

open Native.Pricing (Board)
open CountTests (Boards)

namespace Groups

variable {g : Score m} {R : Nat → Nat} {ε : Nat → ℝ≥0∞}

def power (R : Nat → Nat) : Limits := fun z _ ↦ z^(R z)

def Slow (g : Score m) (q : Nat → Nat) (F : Spot.Test m q) :=
  Attention.ArbitrarilySlow fun R ↦ WindowSmall q (score g (rest F (power R)))

def One (g : Score m) (q : Nat → Nat) := Slow g q (Spot.always m q)

theorem singleton (d : Target.Selectors m q) (p : PublicEvent m) (g : Score m) :
    WindowSmall q (variation d p (Grouping.one m q) g) ↔ WindowSmall q (score g p) := by
  have eq (z k : Nat) : variation d p (Grouping.one m q) g z k = |score g p z k| := by
    change (∑ j : Fin 1, |g z k (fun t ↦ p z k t ∧ (0 : Fin 1) = j)|) = _
    rw [Fin.sum_univ_one]
    simp only [and_true,score]
  simp only [WindowSmall,eq,abs_abs]

theorem Grouped.slow (all : Grouped g q) (F : Spot.Test m q) : Slow g q F := by
  let d : Target.Selectors m q := fun _ ↦ (0,0,0,0)
  intro U grow
  exact ⟨U,grow,fun _ ↦ le_rfl,(singleton d _ _).mp (all F _ d _)⟩

theorem Simultaneous.needed (cmp : Simultaneous g q) (F : Spot.Test m q)
    (low : Slow g q F) : WindowSmall q (score g (FinalTests.event F)) := by
  obtain ⟨U,grow,_,small,high⟩ := cmp
  obtain ⟨R,_,le,ok⟩ := low U grow
  have cut : Within q U (power R) :=
    ⟨1,fun z pos _ _ _ ↦ Nat.pow_le_pow_right pos (le z)⟩
  let d : Target.Selectors m q := fun _ ↦ (0,0,0,0)
  have eq := high.iff_rest d (Grouping.one m q) F small cut
  rw [singleton,singleton] at eq
  exact eq.mpr ok

theorem tests_iff (pm : PolyBound m) (pq : PolyBound q)
    (cmp : Simultaneous g q) (add : ∀ z k, Additive (g z k)) :
    Tests g q ↔ Grouped g q :=
  ⟨fun all ↦ all.grouped pm pq add,fun all F ↦ cmp.needed F (all.slow F)⟩

theorem slow_iff (pm : PolyBound m) (pq : PolyBound q)
    (cmp : Simultaneous g q) (add : ∀ z k, Additive (g z k)) :
    Tests g q ↔ ∀ F : Spot.Test m q, Slow g q F :=
  ⟨fun all ↦ (all.grouped pm pq add).slow,fun all F ↦ cmp.needed F (all F)⟩

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
