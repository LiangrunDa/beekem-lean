module

public import Proofs.BeeKEM.PPT.Frontier.PoolClass

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Training.Pool

variable {P : Nat → Suite} {bits m q r N d L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Neighborhood (Coord value Sub)

def CommonTable (C : Classifier d) (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) :=
  ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ a i bit, ∃ f : Fin (d z+1) → Mask (m z) (q z), ∀ j,
      let t := actual S flex X z k a i bit j
      Good S flex X z k a i bit j → Online.Covers (f (group C z k a i t)) (pos z) k i t

def CompleteTable (C : Classifier d) (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) :=
  ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ a u bit i, ∃ f : Fin (d z+1) → Mask (m z) (q z), ∀ j,
      let t := actual S flex X z k a u bit j
      Screen.Accept k u.val t → Screen.Accept k i.val t →
        Online.Covers (f (group C z k a i t)) (pos z) k i t

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

variable {C : Classifier d}

theorem CommonTable.share (ok : CommonTable C S flex X) : Share C S flex X := by
  filter_upwards [ok] with z table
  intro k low high a i bit x y good valid t same
  obtain ⟨f,all⟩ := table k low high a i bit
  have safe := (all x good).1
  have sub := (all y valid).2
  unfold t at same
  rw [same] at safe
  exact safe.down sub.1 sub.2

theorem CompleteTable.common (ok : CompleteTable C S flex X) : CommonTable C S flex X := by
  filter_upwards [ok] with z table
  intro k low high a i bit
  obtain ⟨f,all⟩ := table k low high a i bit i
  exact ⟨f,fun j h ↦ all j h.1 h.1⟩

theorem CompleteTable.filled (lim : Bounded X) (ok : CompleteTable C S flex X) :
    Filled S flex X := by
  filter_upwards [ok] with z table
  intro k low high a u bit j t hit i marked
  obtain ⟨f,all⟩ := table k low high a u bit i
  exact Online.Cuts.full_of_cover (real_log lim) marked (all j hit marked)

theorem Share.common (ok : Share C S flex X) : CommonTable C S flex X := by
  classical
  filter_upwards [ok] with z ok
  intro k low high a i bit
  let t := actual S flex X z k a i bit
  let f := fun l ↦ pool (fun j : Draws S m q z ↦
    if Good S flex X z k a i bit j ∧ l = group C z k a i (t j) then
      (TracePlan.required (pos z) i (t j)).leaves
    else empty (m z) (q z))
  refine ⟨f,fun j good ↦ ⟨?_,?_⟩⟩
  · apply pool_safe
    intro y
    split
    · rename_i h
      exact ok k low high a i bit j y good h.1 h.2
    exact empty_safe k (t j)
  have sub (c : Coord (m z) (q z))
      (on : value (TracePlan.required (pos z) i (t j)).leaves c = true) :
      value (f (group C z k a i (t j))) c = true := by
    refine pool_iff.mpr ⟨j,?_⟩
    rw [ite_eq_left ⟨good,rfl⟩]
    exact on
  exact ⟨fun u ↦ sub (.inl u),fun w ↦ sub (.inr w)⟩

end Training.Pool

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
