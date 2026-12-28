module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDivisionAll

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

open Cost (Tick ViewBound scanBound scan_poly)
open Wide.Select.Meter (first first_value first_steps)
open Survives (Property)
open Survives.Focus (atSlot)

namespace FiniteChoice

open Finset
variable {n : Nat} (B : Fin (n+1) → Condition m q)

theorem poly_sum (u : Fin (n+1) → Nat → Nat) (bound : ∀ a, PolyBound (u a))
    (s : Finset (Fin (n+1))) : PolyBound (fun z ↦ ∑ a ∈ s, u a z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (PolyBound.const 0)
  | @insert a s h ih =>
    simp only [sum_insert h]
    exact (bound a).add ih

def family : Options m q where
  size _ := n+1
  poly := PolyBound.const _
  pos _ := Nat.succ_pos _
  rule z k a := (B a).rule z k
  run z k a := (B a).test.run z k
  eval z k a := (B a).eval z k
  cheap := by
    choose p pp fee using fun a ↦ (B a).test.cheap
    refine ⟨_,poly_sum p pp univ,fun z k pos a t len views ↦ ?_⟩
    exact (fee a z k pos t len views).trans
      (single_le_sum (f := fun a ↦ p a z) (fun _ _ ↦ Nat.zero_le _) (mem_univ a))

variable (j : Nat → Fin (n+1)) (a : Fin (n+1))

def chooseAt (m q : Nat → Nat) : Spot.Test m q where
  run z _ _ := ⟨decide (j z = a),3⟩
  cheap := ⟨_,PolyBound.const 3,fun _ _ _ _ _ _ ↦ le_rfl⟩

theorem keep {z k : Nat} {V : Suite} {l : Nat} {X : Player V l (m z)}
    (ok : Fixed (((family B).useOne j).rule z k) k X) :
    Fixed ((B a).rule z k) k (EndFilter.wrap ((chooseAt j a m q).run z k) X) := by
  intro Ω G f bit ω
  rw [EndFilter.actual]
  dsimp only
  intro hit
  obtain ⟨eq,pass⟩ := EndFilter.kept _ _ hit.2
  have take : j z = a := of_decide_eq_true pass
  rw [eq] at hit ⊢
  rw [← take]
  exact ok G f bit ω hit

variable (pq : PolyBound q)

theorem flex_fixed (C : FlexCase P bits m q) (ok : FlexFixed ((family B).useOne j) s C.player) :
    FlexFixed (B a) s (selectFlex pq s (chooseAt j a m q) C).player := by
  intro z i ids
  simp only [selectFlex,FinalTests.flex_player]
  exact keep B j a (ok z i ids)

theorem raw_fixed (C : RawCase P bits m q) (ok : RawFixed ((family B).useOne j) s C.player) :
    RawFixed (B a) s (selectRaw pq s (chooseAt j a m q) C).player := by
  intro z i
  simp only [selectRaw,FinalTests.raw_player]
  exact keep B j a (ok z i)

end FiniteChoice

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
