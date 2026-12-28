module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedMove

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

namespace Shared

variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem flex_rare {Y : Label d → Tagged P bits m q σ r} (before : ∀ l, Target.FlexBefore c (Y l))
    (yes : ∀ l, Isolated.FlexYes hh S s (require I J l) (Y l))
    (small : Rare (fun l ↦ flexWeights hh S (Y l)) s I b L) :
    Rare (fun l ↦ flexWeights hh S (Y l)) s (position c) b L := by
  intro z B
  refine le_trans ?_ (small z B)
  refine mul_le_mul_right (Finset.sum_le_sum fun n _ ↦ ?_) _
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  exact transfer s I (position c) b z (bits z)
    (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z)))
    (Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer (Y n.1) j.val z (Derived.tags x)) (s.win z))
    (fun bit ω h ↦ (flex_move (before n.1) (yes n.1) z j bit ω h).1) (B n)

theorem raw_rare {Y : Label d → Phase.Private.Original P bits m σ r} (before : ∀ l, Target.RawBefore c (Y l))
    (yes : ∀ l, Isolated.RawYes hh S s (require I J l) (Y l))
    (small : Rare (fun l ↦ rawWeights hh S (Y l) q) s I b L) :
    Rare (fun l ↦ rawWeights hh S (Y l) q) s (position c) b L := by
  intro z B
  refine le_trans ?_ (small z B)
  refine mul_le_mul_right (Finset.sum_le_sum fun n _ ↦ ?_) _
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  exact transfer s I (position c) b z (bits z)
    (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z)))
    (Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      Data.unchanged (fun _ ↦ rawPlayer q (Y n.1) j.val z) (s.win z))
    (fun bit ω h ↦ (raw_move (before n.1) (yes n.1) z j bit ω h).1) (B n)

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
