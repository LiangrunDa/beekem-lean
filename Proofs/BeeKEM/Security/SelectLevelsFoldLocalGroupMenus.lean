module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalGroupCost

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

variable {u : Nat} {p : 0 < u}

def remainder (F : EndFilter.Test (User M)) (B : Menu M Q c) (p : 0 < u) (k : Nat) :=
  fun t ↦ EndFilter.scored F k t ∧ missed B p k t

noncomputable def loss (f : Value M) (label : Transcript (User M) → Fin n)
    (F : EndFilter.Test (User M)) (B : Menu M Q c) (p : 0 < u) (k : Nat) :=
  ∑ j, |cell f label (EndFilter.scored F k) j - cell f label (remainder F B p k) j|

def Compares (g : Score m) (q : Nat → Nat) (z k c : Nat) (δ : ℝ≥0∞) :=
  ∀ ⦃n : Nat⦄ ⦃part : Partition (m z) (q z) n⦄ (C : Classifier part)
    (i : Slot (q z)) (F : EndFilter.Test (User (m z))) (B : Menu (m z) (q z) c),
      n ≤ c → C.Within c → Charged (q z) c F →
      ENNReal.ofReal |loss (g z k) (part i) F B (Varying.positive q z) k| ≤ δ ∧
      ENNReal.ofReal |amount (g z k) (part i) (EndFilter.scored F k) -
        amount (g z k) (part i) (remainder F B (Varying.positive q z) k)| ≤ δ

def Menus (g : Score m) (q : Nat → Nat) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    Compares g q z k (z^(R z)) (ε z)

def combined (m q : Nat → Nat) (z c : Nat) :=
  c + bill (m z) (q z) (height q z) c

theorem Comparison.apply (ok : Comparison g q z k (combined m q z c) δ) :
    Compares g q z k c δ := by
  intro n part C i F B width read cheap
  have le : c ≤ combined m q z c := Nat.le_add_right _ _
  have paid : Charged (q z) (combined m q z c) (gate B (Varying.positive q z) k) :=
    fun t len views ↦ (gate_steps B _ k t len views).trans
      ((Nat.le_add_left _ c).trans (Nat.le_succ _))
  have low := ok C i F _ (width.trans le)
    (fun r t len views ↦ (read r t len views).trans le)
    (fun t len views ↦ (cheap t len views).trans (Nat.succ_le_succ le)) paid
    (certified k le B F)
  unfold distance at low
  rw [rest_eq] at low
  exact low

theorem menus (pm : PolyBound m) (pq : PolyBound q)
    (test : Tested g q (supported m q)) (add : ∀ z k, Additive (g z k)) : Menus g q := by
  have poly (d : Nat) : PolyBound (fun z ↦ combined m q z (z^d)) := by
    have p : PolyBound (fun z ↦ z^d) := ⟨d,0,fun _ _ ↦ le_rfl⟩
    exact p.add (bill_poly pm pq (poly_height pq) p)
  obtain ⟨R,grow,ε,small,high⟩ := scales test add (combined m q) poly
  exact ⟨R,grow,ε,small,fun z k pos cap ↦ (high z k pos cap).apply⟩

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
