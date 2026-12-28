module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalSum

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

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

namespace Column

open Isolated (near far)
open Cutoff (vote)

namespace Shared

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

theorem nodes_poly (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (fun z ↦ nodes (m z) (q z) d) := by
  induction d with
  | zero => exact PolyBound.const 0
  | succ d ih =>
    exact (((pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 1))).mul ih).add
      (PolyBound.const 1)

theorem leaves_poly (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (fun z ↦ leaves (m z) (q z) d) :=
  Phase.Learning.BatchFit.Many.Meter.pow_poly
    ((pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 1))) d

def widthAt (D : Library m q) (R d z : Nat) :=
  D.size z + nodes (m z) (q z) d * Storage.width (m z) (q z) R

theorem widthAt_poly (D : Library m q) (pm : PolyBound m) (pq : PolyBound q) (R d : Nat) :
    PolyBound (widthAt D R d) :=
  D.poly.add ((nodes_poly pm pq d).mul (Storage.width_poly pm pq R))

abbrev Nodes (m q : Nat → Nat) (d : Nat) :=
  ∀ z, Fin (nodes (m z) (q z) d) → Storage.Table (m z) (q z)

variable (D : Library m q) (pm : PolyBound m) (pq : PolyBound q) (R : Nat) (A : Nodes m q d)

def localBook : Library m q where
  size z := nodes (m z) (q z) d
  poly := nodes_poly pm pq d
  entry := A

noncomputable def enlarge :=
  D.append ((localBook pm pq A).extend (fun _ ↦ R) (Storage.width_poly pm pq R))

theorem avoid (C : Covers D u) (cap : k ≤ q z+2)
    (yes : initial ((enlarge D pm pq R A).entry z) k i t) :
    slice u z k i t ∧ ¬∃ j, (defects (A z j) k i t).card ≤ R := by
  obtain ⟨log,⟨hit,no⟩,_⟩ := yes
  have eq := D.append_iff ((localBook pm pq A).extend (fun _ ↦ R) (Storage.width_poly pm pq R))
    (selector (q := q) m i) z k t
  simp only [Library.serves,at_selector] at eq
  have skip := not_or.mp (mt eq.mpr no)
  exact ⟨⟨log,hit,Classical.byContradiction fun bad ↦ skip.1 (C cap log hit bad)⟩,
    fun near ↦ skip.2 ((Storage.product_iff (A z) log hit).mpr near)⟩

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
