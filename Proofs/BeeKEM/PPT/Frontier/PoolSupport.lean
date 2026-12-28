module

public import Proofs.BeeKEM.PPT.Frontier.PoolBook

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

def Built (F : Signals S m q r L) (flex : Bool) (X : Players P bits m q r)
    (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z))
    (bit : Bool) (j : Draws S m q z) : Prop :=
  let x := actual S flex X z k a i bit j
  ∃ l, Sub (TracePlan.required (pos z) i x).leaves (F z k a i l j) ∧
    ∀ y, (F z k a i l y).OutsideWallet x.log k

def Supports (F : Signals S m q r L) (flex : Bool) (X : Players P bits m q r) : Prop :=
  ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ a i b x, Good S flex X z k a i b x → Built F flex X z k a i b x

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

    {F : Signals S m q r L}

theorem pool_safe {M Q n : Nat} {f : Fin n → Mask M Q} {x : Transcript (User M)}
    (safe : ∀ j, (f j).OutsideWallet x.log k) : (pool f).OutsideWallet x.log k := by
  have sub (c : Coord M Q) (on : value (pool f) c = true) :
      value (allowed Q k x) c = true := by
    obtain ⟨j,hit⟩ := pool_iff.mp on
    exact (sub_allowed_iff.mpr (safe j)).atCoord c hit
  exact sub_allowed_iff.mp ⟨fun u ↦ sub (.inl u),fun w ↦ sub (.inr w)⟩

abbrev Key (m q L : Nat → Nat) (z : Nat) := Fin (L z) × Coord (m z) (q z)

def marked (F : Signals S m q r L) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (j : Draws S m q z) (c : Key m q L z) : Prop :=
  value (F z k a i c.1 j) c.2 = true

theorem unseen {n : Nat} {v : Fin ((2 ^ width S m q z)^n)}
    (grant : Built F flex X z k a i bit j)
    (miss : ¬ found F z k a i n v (actual S flex X z k a i bit j)) :
    ∃ c, marked F z k a i j c ∧ ¬ ∃ w : Fin n, marked F z k a i (finFunctionFinEquiv.symm v w) c := by
  by_contra! observed
  obtain ⟨l,own,safe⟩ := grant
  apply miss
  refine ⟨l,pool_safe (fun _ ↦ safe _),?_⟩
  have sub (c : Coord (m z) (q z))
      (on : value (TracePlan.required (pos z) i (actual S flex X z k a i bit j)).leaves c = true) :
      value (table F z k a i n v l) c = true := by
    obtain ⟨w,yes⟩ := observed (l,c) (own.atCoord c on)
    exact pool_iff.mpr ⟨w,yes⟩
  exact ⟨fun u ↦ sub (.inl u),fun w ↦ sub (.inr w)⟩

theorem card_key (m q L : Nat → Nat) (z : Nat) :
    Fintype.card (Key m q L z) = L z * (m z+1+(q z+1)) := by
  simp [Key,Coord,User,Wide.Slot]

end Training.Pool

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
