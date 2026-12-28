module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestGoal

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

open Pinned (selectFlex selectRaw)
open Cutoff (vote)

structure Division (D : Condition m q) where
  groups : Grouping m q
  part : Pinned.Choice groups → Condition m q
  sound : ∀ (j : Pinned.Choice groups) (d : Target.Selectors m q) z k,
    1 ≤ k → k ≤ q z+2 → ∀ t, Target.At (d z) 0 t.log →
    (D.rule z k).holds t → Spot.label d groups z k t = j z → ((part j).rule z k).holds t

namespace Division

variable (W : Division D) (j : Pinned.Choice W.groups)

def cell (d : Target.Selectors m q) := Pinned.cell d W.groups (Spot.always m q) j

theorem fixed {V : Suite} {n : Nat} {B : Player V n (m z)}
    {d : Target.Selectors m q} (pos : 1 ≤ k) (cap : k ≤ q z+2)
    (before : Target.Before (d z) B) (old : Fixed (D.rule z k) k B) :
    Fixed ((W.part j).rule z k) k (EndFilter.wrap ((W.cell j d).run z k) B) := by
  intro Ω G f bit ω
  rw [EndFilter.actual]
  dsimp only
  intro hit
  obtain ⟨eq,keep⟩ := EndFilter.kept _ _ hit.2
  rw [eq] at hit ⊢
  have yes := old G f bit ω hit
  have atLog := before.run G f k ω (fun _ ↦ bit)
  simp only [cell,Pinned.cell,Spot.byLabel,Spot.testGroup_iff,decide_eq_true_eq] at keep
  exact ((W.part j).rule z k).moves (Survives.visible _)
    (W.sound j d z k pos cap _ atLog ((D.rule z k).moves (OriginalBudget.to_visible _) yes) keep.2)

variable (pq : PolyBound q)

theorem flex_fixed (C : FlexCase P bits m q) (good : FlexFixed D s C.player) :
    FlexFixed (W.part j) s (selectFlex pq s (W.cell j C.d) C).player := by
  intro z i ids
  simp only [selectFlex,FinalTests.flex_player]
  exact W.fixed j (s.pos z) (s.cap z) (C.before z i ids) (good z i ids)

theorem raw_fixed (C : RawCase P bits m q) (good : RawFixed D s C.player) :
    RawFixed (W.part j) s (selectRaw pq s (W.cell j C.d) C).player := by
  intro z i
  simp only [selectRaw,FinalTests.raw_player]
  exact W.fixed j (s.pos z) (s.cap z) (C.before z i) (good z i)

end Division

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
