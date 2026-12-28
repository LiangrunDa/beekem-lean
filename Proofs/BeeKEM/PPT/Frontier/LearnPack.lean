module

public import Proofs.BeeKEM.PPT.Frontier.LearnBook
public import Proofs.BeeKEM.PPT.Frontier.LearnRecord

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

namespace Training

variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

def Compatible {M Q h : Nat} (hh : 0 < h) (k : Nat) (i : Wide.Slot Q)
    (x y : Transcript (User M)) : Prop :=
  ∃ v, Online.Covers (choose hh k i y v) hh k i x

def Good (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z))
    (bit : Bool) (j : Draws S m q z) : Prop :=
  let t := actual S flex X z k a i bit j
  Screen.Accept k i.val t ∧ Every (Q := q z) (pos z) k t

def PackedAt (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool) (L : Nat) : Prop :=
  let t := actual S flex X z k a i bit
  ∀ U : Finset (Draws S m q z), (∀ x ∈ U, Good S flex X z k a i bit x) →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Compatible (pos z) k i (t x) (t y)) → U.card ≤ L

def Packed (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) : Prop :=
  ∃ b : Nat, ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ a i bit, PackedAt S flex X z k a i bit ((z+1)^b)

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

theorem refl_hit (lim : Bounded X) (ok : Good S flex X z k a i bit j) :
    Compatible (pos z) k i (actual S flex X z k a i bit j)
      (actual S flex X z k a i bit j) :=
  choose_covers (real_log lim) ok.1 (ok.2 i ok.1) (real_log lim) ok.1 (.inl rfl)

theorem packed_of_classes {L : Nat} {α : Type} [Fintype α] (small : Fintype.card α ≤ L)
    (lim : Bounded X) (group : Draws S m q z → α)
    (sound : ∀ x y, Good S flex X z k a i bit x → Good S flex X z k a i bit y →
      group x = group y →
      let t := actual S flex X z k a i bit
      allowed (q z) k (t x) = allowed (q z) k (t y) ∨
        (TracePlan.required (pos z) i (t x)).leaves =
        (TracePlan.required (pos z) i (t y)).leaves) :
    PackedAt S flex X z k a i bit L := by
  classical
  intro U good apart
  have inj : Set.InjOn group ↑U := by
    intro x hx y hy same
    by_contra neq
    have gx := good x hx
    have gy := good y hy
    exact apart x hx y hy neq (choose_covers (real_log lim) gx.1 (gx.2 i gx.1)
      (real_log lim) gy.1 (sound x y gx gy same))
  rw [← Finset.card_image_iff.mpr inj]
  exact (Finset.card_le_univ _).trans small

def coveredBy (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool)
    (x y : Draws S m q z) : Prop :=
  Compatible (pos z) k i (actual S flex X z k a i bit x) (shadow S flex X z k a i bit y)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

theorem covers_self (lim : Bounded X) (ok : Good S flex X z k a i bit j) :
    coveredBy S flex X z k a i bit j j := by
  rw [coveredBy,shadow_eq lim ok.1]
  exact refl_hit lim ok

theorem covers_bound {L : Nat} (lim : Bounded X) (pack : PackedAt S flex X z k a i bit L)
    (U : Finset (Draws S m q z)) (good : ∀ x ∈ U, Good S flex X z k a i bit x)
    (apart : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ coveredBy S flex X z k a i bit x y) :
    U.card ≤ L := by
  refine pack U good fun x hx y hy ne ↦ ?_
  have bad := apart x hx y hy ne
  rw [coveredBy,shadow_eq lim (good y hy).1] at bad
  exact bad

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
