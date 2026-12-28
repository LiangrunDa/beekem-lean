module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelayResult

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

def Pays (q : Nat → Nat) (z k l : Nat) {n : Nat} (F : EndFilter.Test (User n)) :=
  ∀ ⦃t⦄, Replay.RealLog (q z) (Varying.positive q z) k t → (F t).value = true →
    ∀ ⦃i : Slot (q z)⦄, Screen.Accept k i.val t →
      Cuts.Full (Varying.positive q z) k i t ∧
        Cuts.price (Varying.positive q z) k i t ≤ l

def Sound (q : Nat → Nat) (s : Schedule q) (L : Nat → Nat) (F : Spot.Test m q) :=
  ∀ z, Pays q z (s.win z) (L z) (F.run z (s.win z))

theorem wrap {Ω : Type} {V : Suite} {n : Nat} {x : Ω}
    {G : Data (User (m z)) Ω V n} {f : Transform Ω n}
    {B : Veil.Player (User (m z)) V n} (limit : Game.QueryBound B (q z+1))
    {F : EndFilter.Test (User (m z))} (good : Pays q z k (L z) F) :
    Runs (paid m q L) z k G f x (EndFilter.wrap F B) := by
  intro w ξ
  rw [EndFilter.actual]
  dsimp only
  intro i hit
  obtain ⟨eq,keep⟩ := EndFilter.kept _ _ hit.1.2
  rw [eq] at hit ⊢
  exact good (Replay.Script.derived (Varying.positive q z) (Family.space q z)
    G f k (x,ξ) w B limit) keep hit

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {F : Spot.Test m q}

theorem Sound.flex (good : Sound q s L F) (T : Tagged P bits m q σ r) :
    FlexRuns hh S (paid m q L) s (FinalTests.tagged F s.win T) := by
  intro z j x
  rw [FinalTests.flex_player]
  exact wrap (Actor.tagged_limit (fix T j) z (Derived.tags x)) (good z)

theorem Sound.raw (good : Sound q s L F) (A : Phase.Private.Original P bits m σ r) :
    RawRuns hh S (paid m q L) s (FinalTests.original F s.win A) := by
  intro z j x
  rw [FinalTests.raw_player]
  exact wrap (Actor.originals_limit q (fix A j) z) (good z)

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
