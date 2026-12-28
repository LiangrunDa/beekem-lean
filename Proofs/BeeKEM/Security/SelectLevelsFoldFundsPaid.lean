module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAlongResult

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

open ByRequest.Static
open Output (Sub)

def paid (m q L : Nat → Nat) : Many.Test m q := fun z k i t ↦
  Cuts.Full (Varying.positive q z) k i t ∧ Cuts.price (Varying.positive q z) k i t ≤ L z

theorem price_same {i : Slot (q z)} {t y : Transcript (User (m z))}
    (follow : Follows t y) :
    Cuts.price (Varying.positive q z) k i t = Cuts.price (Varying.positive q z) k i y := by
  rw [← Shape.bill_eq,← Shape.bill_eq,Native.Pricing.same _ follow]

theorem paid_stable (m q L : Nat → Nat) : Stable (paid m q L) := by
  rintro z k i t y sim _ _ ⟨free,low⟩
  exact ⟨(Native.Pricing.full _ sim).mp free,(price_same sim).ge.trans low⟩

theorem paid_clear (m q L : Nat → Nat) : Past.clear (paid m q L) :=
  ⟨0,fun _ _ _ _ _ _ _ _ _ yes ↦ yes.1⟩

theorem paid_fee (m q : Nat → Nat) (pL : PolyBound L) : Past.affordable (paid m q L) :=
  ⟨_,pL,0,fun _ _ _ _ _ _ _ _ _ yes _ ↦ yes.2⟩

theorem paid_sub (free : Past.clear u) (low : Past.affordable u) :
    ∃ L, PolyBound L ∧ Sub u (paid m q L) := by
  obtain ⟨N,clear⟩ := free
  obtain ⟨L,pL,M,amount⟩ := low
  refine ⟨L,pL,max M N,?_⟩
  intro z k late pos cap i t run hit has
  have h := clear ((le_max_right _ _).trans late) pos cap run hit has
  exact ⟨h,amount ((le_max_left _ _).trans late) pos cap run hit has h⟩

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
