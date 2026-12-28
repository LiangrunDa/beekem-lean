module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCertScore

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

namespace Certificates

abbrev Criterion (m : Nat → Nat) :=
  ∀ z, Nat → Nat → EndFilter.Test (User (m z)) → Prop

def EmptyOK (C : Criterion m) := ∀ z k l, C z k l (fun _ ↦ ⟨false,1⟩)

def Tested (g : Score m) (q : Nat → Nat) (C : Criterion m) :=
  ∀ L, PolyBound L → ∀ (s : Schedule q) (F : Spot.Test m q),
    (∀ z, C z (s.win z) (L z) (F.run z (s.win z))) →
      Negligible fun z ↦ gain (g z (s.win z)) (s.win z) (F.run z (s.win z))

abbrev Item (q : Nat → Nat) (C : Criterion m) (z k c l : Nat) :=
  {F : EndFilter.Test (User (m z)) // Charged (q z) c F ∧ C z k l F}

def picked {B : Nat → Nat} (pB : PolyBound B) {C : Criterion m} (s : Schedule q)
    (i : ∀ z, Item q C z (s.win z) (B z) (L z)) : Spot.Test m q where
  run z _ := (i z).val
  cheap := ⟨_,pB.add (PolyBound.const 1),fun z _ _ ↦ (i z).property.1⟩

noncomputable def peak (g : Score m) (q : Nat → Nat) (C : Criterion m) (B L : Nat → Nat)
    (z k : Nat) :=
  let w := clipped q z k
  ⨆ F : Item q C z w (B z) (L z), gain (g z w) w F.val

variable {g : Score m} {C : Criterion m}

theorem Tested.peak_small (test : Tested g q C) (empty : EmptyOK C) {B : Nat → Nat}
    (pB : PolyBound B) (pL : PolyBound L) : UniformSmall (peak g q C B L) := by
  apply UniformSmall.iff_schedules.mpr
  intro w pos
  let s := Pinned.Schedule.of q w pos
  have avail (z : Nat) : Nonempty (Item q C z (s.win z) (B z) (L z)) :=
    ⟨⟨_,fun _ _ _ ↦ Nat.succ_le_succ (Nat.zero_le _),empty _ _ _⟩⟩
  exact envelope avail (fun z F ↦ gain (g z (s.win z)) (s.win z) F.val)
    (fun i ↦ test L pL s (picked pB s i) (fun z ↦ (i z).property.2))

def Uniform (g : Score m) (q : Nat → Nat) (C : Criterion m) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∀ F : EndFilter.Test (User (m z)), Charged (q z) (z^(R z)) F →
      C z k (z^(R z)) F → gain (g z k) k F ≤ ε z

theorem Tested.uniform (test : Tested g q C) (empty : EmptyOK C) : Uniform g q C := by
  let budget := fun (d z : Nat) ↦ z^d
  have poly (d) : PolyBound (budget d) := ⟨d,0,fun _ _ ↦ le_rfl⟩
  obtain ⟨R,grow,ε,small,high⟩ := slow_limit
    (fun d ↦ peak g q C (budget d) (budget d))
    (fun d ↦ test.peak_small empty (poly d) (poly d))
  refine ⟨R,grow,ε,small,fun z k pos cap F cheap good ↦ ?_⟩
  apply le_trans _ (high z k pos)
  dsimp only [peak]
  rw [show clipped q z k = k from min_eq_left cap]
  exact le_iSup (fun i : Item q C z k (z^(R z)) (z^(R z)) ↦ gain (g z k) k i.val)
    (⟨F,cheap,good⟩ : Item q C z k (z^(R z)) (z^(R z)))

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
