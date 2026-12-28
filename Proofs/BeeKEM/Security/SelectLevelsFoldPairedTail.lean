module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedKI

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full price)
open Separator

namespace Paid

variable {W : Law m} {u : Event m q}

def Tail (W : Law m) (q : Nat → Nat) :=
  ∀ a : Nat, ∃ L : Nat → Nat, PolyBound L ∧ Accuracy a (mass q W (costly m q L))

theorem bounded (pL : PolyBound (CountTests.limit q)) (W : Law m) : Tail W q := by
  intro a
  refine ⟨_,pL,0,fun z _ k _ ↦ ?_⟩
  have no (j : Nat) : costly m q (CountTests.limit q) z j = fun _ ↦ False := by
    funext t
    apply propext
    apply iff_false_intro
    rintro ⟨⟨i,_,high⟩,_⟩
    exact high.price_bounds.1.false
  simp only [mass,no,Weights.empty,mul_zero,zero_le]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq

theorem flex_tail (low : Tail (Many.flexWeights hh S T) q) :
    Directories (Wallet.away (Many.flexWeights hh S T) q) q := by
  intro a
  obtain ⟨L,pL,few⟩ := low a
  refine ⟨menu pm pq pL,?_⟩
  rw [← any_missed,Wallet.mass_away]
  exact few.mono fun z k pos ↦ Many.flex_mono hh S T
    (sub pm pq pL) (clipped_pos q z pos) (clipped_le q z k)

theorem raw_tail (low : Tail (Many.rawWeights hh S A q) q) :
    Directories (Wallet.away (Many.rawWeights hh S A q) q) q := by
  intro a
  obtain ⟨L,pL,few⟩ := low a
  refine ⟨menu pm pq pL,?_⟩
  rw [← any_missed,Wallet.mass_away]
  exact few.mono fun z k pos ↦ Many.raw_mono hh S A q
    (sub pm pq pL) (clipped_pos q z pos) (clipped_le q z k)

variable (ph : PolyBound h) (small : Negligible S.honestError)
include room ok ph small

theorem flex_reduce (sec : WithRegistration S q reveal (flex pm pq S))
    (low : ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r), FlexFast T → Tail (Many.flexWeights hh S T) q) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (CountTests.denied m q) r :=
  Wallet.flex_directories pm pq room ok ph small sec
    (fun {_} pr {_} T fast ↦ flex_tail pm pq (low pr T fast))

theorem flex_short (sec : WithRegistration S q reveal (flex pm pq S))
    (pL : PolyBound (CountTests.limit q)) :
    FlexAll hh S m q ↔ ∀ r, PolyBound r → FlexTest hh S (CountTests.denied m q) r :=
  flex_reduce pm pq room ok ph small sec (fun {_} _ {_} _ _ ↦ bounded pL _)

theorem raw_reduce (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
    (low : ∀ {r : Nat → Nat}, PolyBound r →
      ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r), RawFast q A → Tail (Many.rawWeights hh S A q) q) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (CountTests.denied m q) r :=
  Wallet.raw_directories pm pq room ok ph small sec out
    (fun {_} pr {_} A fast ↦ raw_tail pm pq (low pr A fast))

theorem raw_short (sec : WithRegistration S q reveal (raw pm pq S))
    (out : ∀ J : RawRun P bits pm pq, RandomBits.Unary.Root S.S S.T q S.e (root pm pq S J))
    (pL : PolyBound (CountTests.limit q)) :
    RawAll hh S m q ↔ ∀ r, PolyBound r → RawTest hh S (CountTests.denied m q) r :=
  raw_reduce pm pq room ok ph small sec out (fun {_} _ {_} _ _ ↦ bounded pL _)

end Paid

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
