module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeResult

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

def Bound (g : Score m) (q R : Nat → Nat) (ε : Nat → ℝ≥0∞) :=
  ∀ (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q),
    ∃ N, ∀ z ≥ N, ∀ k, 1 ≤ k → k ≤ q z+2 → Pays q z k (z^(R z)) (F.run z k) →
      ENNReal.ofReal |variation d (event F) G g z k| ≤ ε z

variable (d : Target.Selectors m q) (G : Grouping m q) (F : Spot.Test m q) (g : Score m)

noncomputable def select (b : Bool) : Spot.Test m q :=
  Spot.byLabel d F G (Spot.flags d (event F) G g) b

theorem keeps (b : Bool) {l : Nat} (good : Pays q z k l (F.run z k)) :
    Pays q z k l ((select d G F g b).run z k) := by
  intro t run pass
  exact good run ((Spot.testGroup_iff ..).mp pass).1

theorem sign_eq (b : Bool) (z k : Nat) :
    event (select d G F g b) z k = fun t ↦ event F z k t ∧
      Spot.sign (component d (event F) G g z k) (Spot.label d G z k t) = b := by
  funext t
  simp only [FinalTests.event,EndFilter.scored,select,Spot.byLabel,Spot.testGroup_iff,
    Spot.flags,and_assoc]

theorem variation_eq (add : Additive (g z k)) :
    variation d (event F) G g z k =
      g z k (event (select d G F g true) z k) -
        g z k (event (select d G F g false) z k) := by
  rw [sign_eq,sign_eq]
  exact add.variation (event F z k) (Spot.label d G z k)

theorem charged_late (grow : Growing R) :
    ∃ N, ∀ z ≥ N, ∀ k, 1 ≤ k → Charged (q z) (z^(R z)) (F.run z k) := by
  obtain ⟨_,⟨a,N,le⟩,steps⟩ := F.cheap
  obtain ⟨M,late⟩ := grow.2.2 a
  refine ⟨max 1 (max N M),?_⟩
  intro z hz k pos t len views
  obtain ⟨one,rest⟩ := max_le_iff.mp hz
  obtain ⟨n,u⟩ := max_le_iff.mp rest
  exact (steps z k pos t len views).trans ((le z n).trans
    ((Nat.pow_le_pow_right one (late z u)).trans (Nat.le_succ _)))

theorem groups (all : Common g q) (add : ∀ z k, Additive (g z k)) :
    ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ Bound g q R ε := by
  obtain ⟨R,grow,ε,small,high⟩ := all
  refine ⟨R,grow,_,small.add small,?_⟩
  intro d G F
  obtain ⟨N,first⟩ := charged_late (select d G F g true) grow
  obtain ⟨M,second⟩ := charged_late (select d G F g false) grow
  refine ⟨max N M,?_⟩
  intro z late k pos cap good
  obtain ⟨n,l⟩ := max_le_iff.mp late
  rw [variation_eq d G F g (add z k)]
  exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add
      (high z k pos cap _ (first z n k pos) (keeps d G F g true good))
      (high z k pos cap _ (second z l k pos) (keeps d G F g false good))))

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
