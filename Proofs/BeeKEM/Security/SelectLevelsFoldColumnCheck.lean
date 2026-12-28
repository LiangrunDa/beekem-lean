module

public import Proofs.BeeKEM.Security.SelectLevelsFoldColumnWindows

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

def FlexCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q r : Nat → Nat) :=
  ∀ a : Nat, ∃ b ≥ a, ∃ d ≥ a+1, ∃ (R : Nat) (H : Exempt m),
    (∀ z, (H z).card ≤ R) ∧
      ∀ {σ : Nat → Type} (s : Schedule q) (w : Nat → Bool) (Y : Label d → Tagged P bits m q σ r),
        FlexSet hh S H (high m q b) b (fun z ↦ z^b) s Y →
          ∃ l : Nat, ∀ z ≥ l, (z : ℝ≥0∞)^a *
            (scale m q d z * gain s w (fun l ↦ flexGap hh S (Y l) (vote m)) z) ≤ 1

theorem flex_low (all : Binary.Universal.TaggedKI hh S m q r) (s : Schedule q)
    (w : Nat → Bool) (Y : Label d → Tagged P bits m q σ r) (good : FlexSet hh S H u b L s Y) :
    Negligible fun z ↦ gain s w (fun l ↦ flexGap hh S (Y l) (vote m)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨I,J,_,each,_⟩ := good
  let l : Label d := fun _ ↦ false
  obtain ⟨fast,yes⟩ := each l
  have low := (all (Y l) fast).schedule s.win s.pos
  rw [Phase.Private.flex_eq] at low
  refine low.mono fun z ↦ (gain_le _ _ _ _ l).trans ?_
  rw [magnitude,magnitude,yes.rate]

include pm pq in
theorem flex_bounded (pass : FlexCheck hh S m q r) (fast : FlexFast T) :
    Bounded (flexScore hh S T) q := by
  intro a
  obtain ⟨b,_,d,_,R,H,size,low⟩ := pass a
  obtain ⟨D,v,C,sub,thin⟩ := refine_book (book_covers pm pq b) pm pq (flexWeights hh S T) b
    (amount_poly d (Limit.power b))
  obtain ⟨X,good,stop⟩ := select (flexScore hh S T) (flex_add hh S T) D v R d H size
  let pn := width_poly D pm pq R d
  obtain ⟨l,bound⟩ := low X.s X.sign (flex pm pq pn X T) (flex_set pm pq pn X good sub thin fast)
  refine ⟨D,v,R,d,fun z _ ↦ rate X (flexScore hh S T) z,l,C,fun _ _ ↦ nn,
    fun z hz k pos cap ↦ ⟨stop z k pos cap,?_⟩⟩
  rw [← flex_gain pm pq pn X good]
  exact bound z hz

def RawCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (m q r : Nat → Nat) :=
  ∀ a : Nat, ∃ b ≥ a, ∃ d ≥ a+1, ∃ (R : Nat) (H : Exempt m),
    (∀ z, (H z).card ≤ R) ∧
      ∀ {σ : Nat → Type} (s : Schedule q) (w : Nat → Bool) (Y : Label d → Phase.Private.Original P bits m σ r),
        RawSet hh S H (high m q b) b (fun z ↦ z^b) s Y →
          ∃ l : Nat, ∀ z ≥ l, (z : ℝ≥0∞)^a *
            (scale m q d z * gain s w (fun l ↦ rawGap hh S (Y l) q (vote m)) z) ≤ 1

theorem raw_low (all : Binary.Universal.PlainKI hh S m q r) (s : Schedule q)
    (w : Nat → Bool) (Y : Label d → Phase.Private.Original P bits m σ r) (good : RawSet hh S H u b L s Y) :
    Negligible fun z ↦ gain s w (fun l ↦ rawGap hh S (Y l) q (vote m)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨I,J,_,each,_⟩ := good
  let l : Label d := fun _ ↦ false
  obtain ⟨fast,yes⟩ := each l
  have low := (all (Y l) fast).schedule s.win s.pos
  rw [Phase.Private.raw_eq] at low
  refine low.mono fun z ↦ (gain_le _ _ _ _ l).trans ?_
  rw [magnitude,magnitude,yes.rate]

include pm pq in
theorem raw_bounded (pass : RawCheck hh S m q r) (fast : RawFast q A) :
    Bounded (rawScore hh S A q) q := by
  intro a
  obtain ⟨b,_,d,_,R,H,size,low⟩ := pass a
  obtain ⟨D,v,C,sub,thin⟩ := refine_book (book_covers pm pq b) pm pq (rawWeights hh S A q) b
    (amount_poly d (Limit.power b))
  obtain ⟨X,good,stop⟩ := select (rawScore hh S A q) (raw_add hh S A q) D v R d H size
  let pn := width_poly D pm pq R d
  obtain ⟨l,bound⟩ := low X.s X.sign (raw pm pq pn X A) (raw_set pm pq pn X good sub thin fast)
  refine ⟨D,v,R,d,fun z _ ↦ rate X (rawScore hh S A q) z,l,C,fun _ _ ↦ nn,
    fun z hz k pos cap ↦ ⟨stop z k pos cap,?_⟩⟩
  rw [← raw_gain pm pq pn X good]
  exact bound z hz

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
