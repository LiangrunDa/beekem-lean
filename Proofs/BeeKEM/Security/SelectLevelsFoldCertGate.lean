module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWalletResult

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

def Ensures (D : Condition m q) (z k : Nat) (F : EndFilter.Test (User (m z))) :=
  ∀ ⦃t⦄, Replay.RealLog (q z) (Varying.positive q z) k t →
    Game.Accept k true t → (F t).value = true → (D.rule z k).holds t

theorem safe {V : Suite} {n : Nat} {B : Veil.Player (User (m z)) V n}
    {F : EndFilter.Test (User (m z))} (limit : Game.QueryBound B (q z+1))
    (good : Ensures D z k F) : Survives.Safe (D.rule z k) k (EndFilter.wrap F B) := by
  intro Ω G f w ω
  rw [EndFilter.actual]
  dsimp only
  intro hit
  obtain ⟨eq,keep⟩ := EndFilter.kept _ _ hit.2
  rw [eq] at hit ⊢
  exact (D.rule z k).moves (Survives.visible _) (good
    (Replay.Script.derived (Varying.positive q z) (Family.space q z) G f k ω w B limit) hit keep)

def Along (D : Condition m q) (s : Schedule q) (F : Spot.Test m q) :=
  ∀ z, Ensures D z (s.win z) (F.run z (s.win z))

variable {F : Spot.Test m q}

theorem Along.flex (good : Along D s F) (T : Tagged P bits m q σ r) :
    FlexSafe D s (FinalTests.tagged F s.win T) := by
  intro z i tags
  rw [FinalTests.flex_player]
  exact safe (Actor.tagged_limit (fix T i) z tags) (good z)

theorem Along.raw (good : Along D s F) (A : Phase.Private.Original P bits m σ r) :
    RawSafe D s (FinalTests.original F s.win A) := by
  intro z i
  rw [FinalTests.raw_player]
  exact safe (Actor.originals_limit q (fix A i) z) (good z)

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
