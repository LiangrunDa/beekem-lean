module

public import Proofs.BeeKEM.Security.SelectLevelsFoldVaryChoice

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

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Recovery

open Attention (Law mass)
open ByRequest
open Share (Point weighted Thin)
open Finset
variable {W : Law m} {R : Nat → Nat} {d : Nat} {ε : Nat → ℝ≥0∞}

namespace Vary

variable {pq : PolyBound q} {U : Nat → Nat}

def unrestricted (m : Nat → Nat) : Criterion m := fun _ _ _ _ ↦ True

theorem tested (small : Groups.Tests g q) : Tested g q (unrestricted m) := by
  intro L bound s F _
  obtain ⟨ε,low,high⟩ := small F
  exact low.mono (fun z ↦ high z (s.win z) (s.pos z) (s.cap z))

def Initial (g : Score m) (q : Nat → Nat) (z k c : Nat) (δ : ℝ≥0∞) :=
  ∀ ⦃n : Nat⦄ ⦃part : Partition (m z) (q z) n⦄ (C : Classifier part)
    (i : Slot (q z)) (F : EndFilter.Test (User (m z))),
      n ≤ c → C.Within c → Charged (q z) c F →
      ENNReal.ofReal |amount (g z k) (part i) (EndFilter.scored F k)| ≤ δ

theorem initial (add : Additive (g z k))
    (high : ∀ F, Charged (q z) (charge c) F → gain (g z k) k F ≤ δ) :
    Initial g q z k c (δ+δ) := by
  intro n part C i F width read cheap
  let H : EndFilter.Test (User (m z)) := fun _ ↦ ⟨true,1⟩
  have free : Charged (q z) c H := fun _ _ _ ↦ Nat.succ_pos _
  let sign := Spot.sign (cell (g z k) (part i) (EndFilter.scored (joint F H) k))
  have low (b : Bool) := high _ (Local.pays width read cheap free i sign b)
  have eq : EndFilter.scored F k = EndFilter.scored (joint F H) k := by
    funext t
    simp [EndFilter.scored,joint,H]
  rw [eq,← distance_eq _ _ _ _ _ add,by_sign _ _ _ _ C i add]
  exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (low true) (low false)))

theorem all_groups (small : Groups.Tests g q) (add : ∀ z k, Additive (g z k)) :
    ∃ U, Growing U ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
      Initial g q z k (z^(U z)) (ε z) := by
  let p := fun (d z : Nat) ↦ z^d
  have poly (d) : PolyBound (p d) := ⟨d,0,fun _ _ ↦ le_rfl⟩
  have empty : EmptyOK (unrestricted m) := fun _ _ _ ↦ trivial
  obtain ⟨U,grow,ε,low,high⟩ := slow_limit
    (fun d ↦ peak g q (unrestricted m) (fun z ↦ charge (p d z)) (p d))
    (fun d ↦ (tested small).peak_small empty (charge_poly (poly d)) (poly d))
  refine ⟨U,grow,_,low.add low,fun z k pos cap ↦ initial (add z k) ?_⟩
  intro F cheap
  apply le_trans _ (high z k pos)
  dsimp only [peak]
  rw [show clipped q z k = k from min_eq_left cap]
  let c := z^(U z)
  exact le_iSup (fun i : Item q (unrestricted m) z k (charge c) c ↦ gain (g z k) k i.val)
    (⟨F,cheap,trivial⟩ : Item q (unrestricted m) z k (charge c) c)

end Vary

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
