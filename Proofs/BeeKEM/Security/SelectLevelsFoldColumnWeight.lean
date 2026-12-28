module

public import Proofs.BeeKEM.Security.SelectLevelsFoldColumnEnd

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

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

namespace Column

open Isolated (near far)
open Cutoff (vote)

variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pn : PolyBound N) (X : Trial m q N d)

open Finset (sum_congr)

theorem flex_weight (T : Tagged P bits m q σ r) (gate : Spot.Test m q) (s : Schedule q) (z : Nat)
    (p : Transcript (User (m z)) → Prop) (yes : ∀ t, p t → t.guess = true) :
    (flexWeights hh S (FinalTests.tagged gate s.win T) z (s.win z)).value p =
      (flexWeights hh S T z (s.win z)).value (fun t ↦ p t ∧
        (gate.run z (s.win z) t).value = true) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flexWeights,FinalTests.flex_player,blend]
  refine congrArg (· / _) (sum_congr rfl fun j _ ↦ ?_)
  exact EndFilter.weight (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (s.win z) (flexPlayer T j.val z) (S.S z)
    (gate.run z (s.win z)) yes

theorem flex_rare (T : Tagged P bits m q σ r) (ok : Fits X H v)
    (thin : Thin (flexWeights hh S T) v b (amount d L)) :
    Rare (fun l ↦ flexWeights hh S (flex pm pq pn X T l)) X.s X.slot b L := by
  apply rare_of_each
  intro z l B
  unfold flex
  rw [flex_weight T (check pm pq pn X l) X.s z _ (fun _ h ↦ h.1)]
  refine le_trans ?_ (thin z _ (X.s.cap z) (X.slot z) B)
  refine mul_le_mul_right ?_ _
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  refine Replay.Script.weight (high := Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j.val z) (S.S z)
    (Actor.tagged_limit (fix T j.val) z) (Family.space q z) (hh z) ?_
  intro t run h
  have go := (Leaf.test_iff pm pq pn (X.cell l) _ _ _ run.log.toActual).mp ⟨h.1.1,h.2⟩
  exact ⟨((ok z).1 l).2 _ go,h.1.2⟩

theorem raw_weight (A : Phase.Private.Original P bits m σ r) (gate : Spot.Test m q) (s : Schedule q) (z : Nat)
    (p : Transcript (User (m z)) → Prop) (yes : ∀ t, p t → t.guess = true) :
    (rawWeights hh S (FinalTests.original gate s.win A) q z (s.win z)).value p =
      (rawWeights hh S A q z (s.win z)).value (fun t ↦ p t ∧
        (gate.run z (s.win z) t).value = true) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [rawWeights,FinalTests.raw_player,blend]
  refine congrArg (· / _) (sum_congr rfl fun j _ ↦ ?_)
  exact EndFilter.weight (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (s.win z) (fun _ ↦ rawPlayer q A j.val z) (S.S z)
    (gate.run z (s.win z)) yes

theorem raw_rare (A : Phase.Private.Original P bits m σ r) (ok : Fits X H v)
    (thin : Thin (rawWeights hh S A q) v b (amount d L)) :
    Rare (fun l ↦ rawWeights hh S (raw pm pq pn X A l) q) X.s X.slot b L := by
  apply rare_of_each
  intro z l B
  unfold raw
  rw [raw_weight A (check pm pq pn X l) X.s z _ (fun _ h ↦ h.1)]
  refine le_trans ?_ (thin z _ (X.s.cap z) (X.slot z) B)
  refine mul_le_mul_right ?_ _
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  refine Replay.Script.weight (high := Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged (fun _ ↦ rawPlayer q A j.val z) (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A j.val) z) (Family.space q z) (hh z) ?_
  intro t run h
  have go := (Leaf.test_iff pm pq pn (X.cell l) _ _ _ run.log.toActual).mp ⟨h.1.1,h.2⟩
  exact ⟨((ok z).1 l).2 _ go,h.1.2⟩

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
