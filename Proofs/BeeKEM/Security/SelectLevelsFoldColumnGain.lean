module

public import Proofs.BeeKEM.Security.SelectLevelsFoldColumnWeight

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

noncomputable def gain (s : Schedule q) (w : Nat → Bool) (g : Label d → Amount) (z : Nat) :=
  ENNReal.ofReal (max 0 (univ.inf' univ_nonempty fun l ↦
    if w z then g l z (s.win z) else -(g l z (s.win z))))

theorem gain_le (s : Schedule q) (w : Nat → Bool) (g : Label d → Amount) (z : Nat) (l : Label d) :
    gain s w g z ≤ magnitude (g l) z (s.win z) := by
  apply ENNReal.ofReal_le_ofReal
  refine max_le (abs_nonneg _) (le_trans (Finset.inf'_le _ (mem_univ l)) ?_)
  split
  · exact le_abs_self _
  · exact neg_le_abs _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pn : PolyBound N) (X : Trial m q N d)

theorem flex_gain (ok : Fits X H v) (T : Tagged P bits m q σ r) (z : Nat) :
    gain X.s X.sign (fun l ↦ flexGap hh S (flex pm pq pn X T l) (vote m)) z =
      ENNReal.ofReal (rate X (flexScore hh S T) z) := by
  have eq (l : Label d) :
      flexGap hh S (flex pm pq pn X T l) (vote m) z (X.s.win z) =
        flexScore hh S T z (X.s.win z) (region X z l) :=
    (Isolated.FlexYes.rate (flex_yes pm pq pn X ok T l) z).symm.trans
      (Leaf.flex_rate pm pq pn (X.cell l) hh S T X.s z)
  simp only [gain,eq,rate,value,Storage.Branch.Cells.oriented,region]

theorem raw_gain (ok : Fits X H v) (A : Phase.Private.Original P bits m σ r) (z : Nat) :
    gain X.s X.sign (fun l ↦ rawGap hh S (raw pm pq pn X A l) q (vote m)) z =
      ENNReal.ofReal (rate X (rawScore hh S A q) z) := by
  have eq (l : Label d) :
      rawGap hh S (raw pm pq pn X A l) q (vote m) z (X.s.win z) =
        rawScore hh S A q z (X.s.win z) (region X z l) :=
    (Isolated.RawYes.rate (raw_yes pm pq pn X ok A l) z).symm.trans
      (Leaf.raw_rate pm pq pn (X.cell l) hh S A X.s z)
  simp only [gain,eq,rate,value,Storage.Branch.Cells.oriented,region]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def FlexSet (hh : ∀ z, 0 < h z) (S : Setup P bits) (H : Exempt m) (u : Test m q) (b : Nat)
    (L : Nat → Nat) (s : Schedule q) (Y : Label d → Tagged P bits m q σ r) :=
  ∃ (I : Location q) (J : Regions m d),
    Fixed H s I J u ∧ (∀ l, FlexFast (Y l) ∧
      Isolated.FlexYes hh S s (require I J l) (Y l)) ∧ Rare (fun l ↦ flexWeights hh S (Y l)) s I b L

theorem flex_set (ok : Fits X H v) (sub : ∀ z k i t, v z k i t → u z k i t)
    (thin : Thin (flexWeights hh S T) v b (amount d L)) (fast : FlexFast T) :
    FlexSet hh S H u b L X.s (flex pm pq pn X T) :=
  ⟨X.slot,region X,fixed ok sub,fun l ↦
    ⟨FinalTests.flex_fast pq fast (check pm pq pn X l) X.s.pos,flex_yes pm pq pn X ok T l⟩,
    flex_rare pm pq pn X T ok thin⟩

def RawSet (hh : ∀ z, 0 < h z) (S : Setup P bits) (H : Exempt m) (u : Test m q) (b : Nat)
    (L : Nat → Nat) (s : Schedule q) (Y : Label d → Phase.Private.Original P bits m σ r) :=
  ∃ (I : Location q) (J : Regions m d),
    Fixed H s I J u ∧ (∀ l, RawFast q (Y l) ∧
      Isolated.RawYes hh S s (require I J l) (Y l)) ∧ Rare (fun l ↦ rawWeights hh S (Y l) q) s I b L

theorem raw_set (ok : Fits X H v) (sub : ∀ z k i t, v z k i t → u z k i t)
    (thin : Thin (rawWeights hh S A q) v b (amount d L)) (fast : RawFast q A) :
    RawSet hh S H u b L X.s (raw pm pq pn X A) :=
  ⟨X.slot,region X,fixed ok sub,fun l ↦
    ⟨FinalTests.raw_fast pq fast (check pm pq pn X l) X.s.pos,raw_yes pm pq pn X ok A l⟩,
    raw_rare pm pq pn X A ok thin⟩

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
