module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRescueMass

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

def pad {c l : Nat} (le : c ≤ l) (B : Menu M Q c) : Menu M Q l where
  size := B.size
  bound := B.bound.trans le
  entry := B.entry
  read := B.read
  fee a t len views := (B.fee a t len views).trans le

theorem size_mono {d e : Nat} (q : Nat → Nat) (le : d ≤ e) (cap : e ≤ z) :
    size q z d ≤ size q z e := by
  have p : z^d ≤ z^e := by
    by_cases pos : 1 ≤ z
    · exact Nat.pow_le_pow_right pos le
    have eq : d = e := by omega
    exact eq ▸ le_rfl
  have sq := Nat.mul_le_mul p p
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 sq) _)
    (Nat.add_le_add_left sq _)

def kept (W : Law m) (pq : PolyBound q) (z k d : Nat) (F : EndFilter.Test (User (m z))) :=
  fun t ↦ EndFilter.scored F k t ∧ residual W pq z k d t

def Bounds (g : Score m) (W : Law m) (pq : PolyBound q) (z k d c : Nat) (δ : ℝ≥0∞) :=
  ∀ ⦃n : Nat⦄ ⦃part : Partition (m z) (q z) n⦄ (C : Classifier part)
    (i : Slot (q z)) (F : EndFilter.Test (User (m z))),
      n ≤ c → C.Within c → Charged (q z) c F →
      ENNReal.ofReal (abs (∑ j, |cell (g z k) (part i) (EndFilter.scored F k) j -
        cell (g z k) (part i) (kept W pq z k d F) j|)) ≤ δ ∧
      ENNReal.ofReal |amount (g z k) (part i) (EndFilter.scored F k) -
        amount (g z k) (part i) (kept W pq z k d F)| ≤ δ

def Stable (g : Score m) (W : Law m) (pq : PolyBound q) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∀ d ≤ R z, Bounds g W pq z k d (z^(R z)) (ε z)

theorem of_compare (W : Law m) (pq : PolyBound q) {e : Nat} (le : d ≤ e) (cap : e ≤ z)
    (ok : Compares g q z k (size q z e) δ) : Bounds g W pq z k d (z^e) δ := by
  intro n part C i F width read cheap
  let B := chosen W pq z k d
  let M := pad (size_mono q le cap) B
  have inc : z^e ≤ size q z e := left
  have low := ok C i F M (width.trans inc) (fun i t len views ↦ (read i t len views).trans inc)
    (fun t len views ↦ (cheap t len views).trans (Nat.succ_le_succ inc))
  have eq : remainder F M (Varying.positive q z) k = kept W pq z k d F := by
    unfold kept
    rw [← missed_eq]
    rfl
  unfold loss at low
  rw [eq] at low
  exact low

theorem stable (pm : PolyBound m) (pq : PolyBound q) (W : Law m)
    (test : Tested g q (supported m q)) (add : ∀ z k, Additive (g z k)) : Stable g W pq := by
  let cost := fun z c ↦ combined m q z (capacity (q z) c)
  have poly (d : Nat) : PolyBound (fun z ↦ cost z (z^d)) := by
    have p := capacity_poly pq (L := fun z ↦ z^d) ⟨d,0,fun _ _ ↦ le_rfl⟩
    exact p.add (bill_poly pm pq (poly_height pq) p)
  obtain ⟨R,grow,ε,small,high⟩ := scales test add cost poly
  exact ⟨R,grow,ε,small,fun z k pos cap d le ↦
    of_compare W pq le (grow.2.1 z) (high z k pos cap).apply⟩

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
