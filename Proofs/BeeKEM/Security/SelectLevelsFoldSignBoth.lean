module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignMean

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

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

open Storage.Branch.Cells (initial missed)

def width (D : Library m q) (R d z : Nat) :=
  let n := (q z+3) * (length (m z) (q z) d * (q z+1)) * Storage.width (m z) (q z) R
  D.size z + n + n

noncomputable def attach (D : Library m q) (pm : PolyBound m) (pq : PolyBound q)
    (R : Nat) (A : Bool → Batch m q d) :=
  (D.append (library (A true) pm pq R)).append (library (A false) pm pq R)

variable (D : Library m q) (pm : PolyBound m) (pq : PolyBound q) (R d : Nat)

include pm pq in
theorem width_poly : PolyBound (width D R d) := by
  let n := ((pq.add (PolyBound.const 3)).mul
    ((length_poly pm pq d).mul (pq.add (PolyBound.const 1)))).mul (Storage.width_poly pm pq R)
  exact (D.poly.add n).add n

theorem avoid (cap : k ≤ q z+2) (C : Covers D u) (A : Bool → Batch m q d) (v : Bool)
    (yes : initial ((attach D pm pq R A).entry z) k i t) :
    slice u z k i t ∧ ¬∃ w, (defects (A v z k w i) k i t).card ≤ R := by
  have log := yes.1
  obtain ⟨score,no⟩ := yes.2.1
  let l := library (A true) pm pq R
  let r := library (A false) pm pq R
  have h := (D.append l).append_iff r (selector (q := q) m i) z k t
  rw [D.append_iff l] at h
  simp only [Library.serves,at_selector] at h
  have bad := not_or.mp (mt h.mpr no)
  have left := not_or.mp bad.1
  refine ⟨⟨log,score,Classical.byContradiction fun small ↦ left.1 (C cap log score small)⟩,fun few ↦ ?_⟩
  have good := hit (A v) pm pq cap log score few
  cases v
  · exact bad.2 good
  exact left.2 good

def Tall (F : Score m) (D : Library m q) (u : Test m q) (R d : Nat) (τ : Nat → Nat → ℝ)
    (z k : Nat) (i : Slot (q z)) (v : Bool) :=
  Fork (Storage.Branch.focus i) k R
    (Positive (F z k) v (width D R d z) k i (τ z k)) d (slice u z k i)

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
