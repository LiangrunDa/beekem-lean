module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideBound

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

open Lottery.Retry (mean)

def included (D : Library m q) : PublicEvent m :=
  fun z k t ↦ Game.Accept k true t ∧ All (D.entry z) k t

def excluded (D : Library m q) : PublicEvent m :=
  fun z k t ↦ Game.Accept k true t ∧ ¬ All (D.entry z) k t

theorem apart (D : Library m q) (z k t) (yes : included D z k t) : ¬excluded D z k t :=
  fun no ↦ no.2 yes.2

theorem split (D : Library m q) (z k : Nat) :
    Game.Accept (U := User (m z)) k true = fun t ↦ excluded D z k t ∨ included D z k t := by
  funext t
  simp only [excluded,included]
  apply propext
  tauto

theorem accepted (D : Library m q) (pm : PolyBound m) (pq : PolyBound q) (z k : Nat) :
    EndFilter.scored ((inspect D pm pq).run z k) k = included D z k := by
  funext t
  exact propext (and_congr_right fun _ ↦ Storage.Many.checked _ _ _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (D : Library m q) (pm : PolyBound m) (pq : PolyBound q)

noncomputable def flexGap (T : Tagged P bits m q σ r) (e : PublicEvent m) : Amount := fun z k ↦
  mean fun j : Fin (Phase.Private.count r z) ↦
    diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)
      (fun _ ↦ e z k))

theorem flex_included (T : Tagged P bits m q σ r) (w : Nat → Nat) (z : Nat) :
    totalFlex hh S (FinalTests.tagged (inspect D pm pq) w T) z (w z) =
      flexGap hh S T (included D) z (w z) := by
  unfold totalFlex Phase.Randomize.avg flexGap
  refine congrArg mean (funext fun j ↦ ?_)
  unfold Residual.flexTotal
  dsimp only
  rw [FinalTests.flex_player,EndFilter.flex_rate,accepted]

theorem flex_accept (T : Tagged P bits m q σ r) (z k : Nat) :
    totalFlex hh S T z k =
      flexGap hh S T (fun _ k ↦ Game.Accept k true) z k := by
  rfl

noncomputable def rawGap (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (e : PublicEvent m) : Amount := fun z k ↦
  mean fun j : Fin (Phase.Private.count r z) ↦
    diff (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z)
      (fun _ ↦ e z k))

theorem raw_included (A : Phase.Private.Original P bits m σ r) (w : Nat → Nat) (z : Nat) :
    totalRaw m q h hh S (FinalTests.original (inspect D pm pq) w A) z (w z) =
      rawGap hh S A q (included D) z (w z) := by
  unfold totalRaw Phase.Randomize.avg rawGap
  refine congrArg mean (funext fun j ↦ ?_)
  unfold Residual.rawTotal
  dsimp only
  rw [FinalTests.raw_player,EndFilter.raw_rate,accepted]

theorem raw_accept (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (z k : Nat) :
    totalRaw m q h hh S A z k =
      rawGap hh S A q (fun _ k ↦ Game.Accept k true) z k := by
  unfold totalRaw Phase.Randomize.avg rawGap
  refine congrArg mean (funext fun j ↦ ?_)
  unfold Residual.rawTotal Groups.originalRate Endpoint.actual
  rw [Data.original]
  rfl

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
