module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchLibrary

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

open Storage.Branch (Request Word Fork focus covers above)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

open Storage.Branch (nonempty)

def portion (u : Test m q) (z k : Nat) (i : Slot (q z)) : Storage.Branch.Event (m z) := fun t ↦
  k ≤ q z+2 ∧ Timing.Actual t.dag t.log ∧ Screen.Accept k i.val t ∧ ¬ u z k i t

def Shallow (u : Test m q) (R d : Nat) : Prop :=
  ∀ z k (i : Slot (q z)), ¬ Fork (Storage.Branch.focus i) k R Storage.Branch.nonempty d (portion u z k i)

theorem lower (C : Covers D u)
    (tree : Fork (Storage.Branch.focus i) k R Storage.Branch.nonempty d (portion u z k i)) : 2^d ≤ D.size z :=
  Storage.Branch.single_lower tree (D.entry z) fun _ h ↦ C h.1 h.2.1 h.2.2.1 h.2.2.2

theorem upper (pm : PolyBound m) (pq : PolyBound q) (stop : Shallow u R d) :
    ∃ D : Library m q, Covers D u ∧
      ∀ z, D.size z = (q z+3) * (length (m z) (q z) d * (q z+1)) *
        Storage.width (m z) (q z) R := by
  choose B good using fun z k i ↦ Storage.Branch.exact_cover (stop z k i)
  let A : Batch m q d := fun z k w i ↦ B z k i w i
  refine ⟨library A pm pq R,?_,fun _ ↦ rfl⟩
  intro z k cap t log i yes no
  obtain ⟨w,close⟩ := good z k i t ⟨cap,log,yes,no⟩
  exact hit A pm pq cap log yes ⟨w,close i rfl⟩

theorem Shallow.covers (stop : Shallow u R d) (pm : PolyBound m) (pq : PolyBound q) :
    ∃ D : Library m q, Covers D u := by
  obtain ⟨D,good,_⟩ := upper pm pq stop
  exact ⟨D,good⟩

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
