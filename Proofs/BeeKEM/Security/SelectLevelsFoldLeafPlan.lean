module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLeafCheck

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

structure Pick (m q n : Nat) where
  slot : Slot q
  tables : Fin n → Storage.Table m q
  mask : Storage.Branch.Cells.Mask m q

instance {m q n : Nat} : Inhabited (Pick m q n) :=
  ⟨⟨0,fun _ _ _ ↦ false,fun _ _ _ ↦ true⟩⟩

def Pick.scored {m q n : Nat} (x : Pick m q n) (k : Nat) :=
  Storage.Branch.Cells.select x.tables k x.slot x.mask

abbrev Plan (m q N : Nat → Nat) := ∀ z, Pick (m z) (q z) (N z)

variable (pm : PolyBound m) (pq : PolyBound q) (pn : PolyBound N) (A : Plan m q N)

noncomputable def test : Spot.Test m q :=
  ⟨fun z k t ↦ Storage.Branch.Cells.screen (A z).tables k t (A z).slot (A z).mask
    (Storage.Branch.Cells.prior (A z).slot),_,Storage.Branch.Cells.poly pm pq pn,
    fun z k _ t len views ↦ Storage.Branch.Cells.steps (A z).tables k t (A z).slot (A z).mask
      (Storage.Branch.Cells.prior (A z).slot) len views⟩

theorem test_iff (z k : Nat) (t : Transcript (User (m z))) (log : Timing.Actual t.dag t.log) :
    t.guess = true ∧ ((test pm pq pn A).run z k t).value = true ↔ (A z).scored k t :=
  Storage.Branch.Cells.screen_iff _ _ _ _ _ log

theorem scored_eq (z k : Nat) :
    (fun t : Transcript (User (m z)) ↦ Timing.Actual t.dag t.log ∧ EndFilter.scored ((test pm pq pn A).run z k) k t) =
      (A z).scored k := by
  funext t
  apply propext
  constructor
  · exact fun h ↦ (test_iff pm pq pn A z k t h.1).mp ⟨h.2.1.2,h.2.2⟩
  exact fun yes ↦ ⟨yes.1.1,yes.1.2.1.1.1,((test_iff pm pq pn A z k t yes.1.1).mpr yes).2⟩

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
