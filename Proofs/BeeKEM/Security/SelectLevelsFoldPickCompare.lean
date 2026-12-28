module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPickCost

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

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

def remainder (F : EndFilter.Test (User M)) (tag : Partition M Q l)
    (B : Fin l → Menu M Q c) (p : 0 < u) (k : Nat) :=
  fun t ↦ EndFilter.scored F k t ∧ missed B p k t tag

def cost (m q : Nat → Nat) (z c : Nat) := combined c + charge (m z) (q z) (height q z) c

theorem cost_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ cost m q z (L z)) :=
  ((pl.mul pl).add pl).add (charge_poly pm pq (poly_height pq) pl)

def Compared (g : Score m) (q : Nat → Nat) (z k c : Nat) (δ : ℝ≥0∞) :=
  ∀ ⦃n l : Nat⦄ ⦃part : Partition (m z) (q z) n⦄ ⦃tag : Partition (m z) (q z) l⦄
    (D : Classifier part) (C : Classifier tag) (i : Slot (q z))
    (F : EndFilter.Test (User (m z))) (B : Fin l → Menu (m z) (q z) c),
      n ≤ c → D.Within c → l ≤ c → C.Within c → Charged (q z) c F →
      let a := EndFilter.scored F k
      let b := remainder F tag B (Varying.positive q z) k
      ENNReal.ofReal (abs (∑ j, |cell (g z k) (part i) a j - cell (g z k) (part i) b j|)) ≤ δ ∧
      ENNReal.ofReal |amount (g z k) (part i) a - amount (g z k) (part i) b| ≤ δ

def Uniform (g : Score m) (q : Nat → Nat) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    Compared g q z k (z^(R z)) (ε z)

theorem compare (ok : Comparison g q z k (cost m q z c) δ) : Compared g q z k c δ := by
  intro n l part tag D C i F B nle rd lle rc paid
  have le : combined c ≤ cost m q z c := Nat.le_add_right _ _
  have inc : c ≤ cost m q z c := (Nat.le_add_left _ _).trans le
  have cheap : Charged (q z) (cost m q z c) (gate C B (Varying.positive q z) k) := by
    intro t len views
    exact (steps lle rc B _ k t len views).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  have low := ok D i F _ (nle.trans inc)
    (fun j t len views ↦ (rd j t len views).trans inc)
    (fun t len views ↦ (paid t len views).trans (Nat.succ_le_succ inc)) cheap
    (certified k C lle B F le)
  unfold distance at low
  rw [rest_eq] at low
  exact low

theorem uniform (pm : PolyBound m) (pq : PolyBound q)
    (test : Tested g q (supported m q)) (add : ∀ z k, Additive (g z k)) : Uniform g q := by
  obtain ⟨R,grow,ε,small,ok⟩ := scales test add (cost m q)
    (fun d ↦ cost_poly pm pq (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩)
  exact ⟨R,grow,ε,small,fun z k pos cap ↦ compare (ok z k pos cap)⟩

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
