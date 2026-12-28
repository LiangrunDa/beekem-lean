module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelSup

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

noncomputable def peak (g : Score m) (q B L : Nat → Nat) (z k : Nat) :=
  let w := clipped q z k
  ⨆ F : Item m q z w (B z) (L z), gain (g z w) w F.val

def OnSchedules (g : Score m) (q L : Nat → Nat) :=
  ∀ (s : Schedule q) (F : Spot.Test m q), Sound q s L F →
    Negligible fun z ↦ gain (g z (s.win z)) (s.win z) (F.run z (s.win z))

theorem uniform {g : Score m} (along : OnSchedules g q L) {B : Nat → Nat} (pB : PolyBound B) :
    UniformSmall (peak g q B L) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  let s := Pinned.Schedule.of q w pos
  exact envelope (fun z ↦ available m q z (s.win z) (B z) (L z))
    (fun z F ↦ gain (g z (s.win z)) (s.win z) F.val)
    (fun i ↦ along s (picked pB s i) (picked_sound pB s i))

theorem le_peak {g : Score m} {B : Nat → Nat} {F : EndFilter.Test (User (m z))}
    (cap : k ≤ q z+2) (cheap : Charged (q z) (B z) F) (good : Pays q z k (L z) F) :
    gain (g z k) k F ≤ peak g q B L z k := by
  unfold peak
  rw [show clipped q z k = k from min_eq_left cap]
  exact le_iSup (fun i : Item m q z k (B z) (L z) ↦ gain (g z k) k i.val)
    (⟨F,cheap,good⟩ : Item m q z k (B z) (L z))

def Common (g : Score m) (q : Nat → Nat) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∀ F : EndFilter.Test (User (m z)), Charged (q z) (z^(R z)) F →
      Pays q z k (z^(R z)) F → gain (g z k) k F ≤ ε z

theorem common {g : Score m}
    (all : ∀ L, PolyBound L → OnSchedules g q L) : Common g q := by
  let budget := fun (d z : Nat) ↦ z^d
  have poly (d) : PolyBound (budget d) := ⟨d,0,fun _ _ ↦ le_rfl⟩
  obtain ⟨R,grow,ε,small,high⟩ := slow_limit
    (fun d ↦ peak g q (budget d) (budget d))
    (fun d ↦ uniform (all _ (poly d)) (poly d))
  refine ⟨R,grow,ε,small,fun z k pos cap F cheap good ↦ ?_⟩
  exact (le_peak (B := budget (R z)) (L := budget (R z)) cap cheap good).trans (high z k pos)

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
