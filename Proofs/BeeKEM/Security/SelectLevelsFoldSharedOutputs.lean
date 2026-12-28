module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedGreedy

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

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

def budget (D : Library m q) (L : Nat → Nat) (b R d z : Nat) :=
  D.size z + extra m q (amount d L) b z + nodes (m z) (q z) d * Storage.width (m z) (q z) R

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq

theorem flex_outputs (C : FlexCase P bits m q) (cover : Covers D u) (b R d : Nat)
    (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (s : Schedule q) (w : Nat → Bool) :
    ∃ (E : Library m q) (gates : Gates m q d),
      E.size = budget D L b R d ∧ FlexValid hh S H u b L s C.d (flex_family C s gates) ∧
      ∀ z, flexEvent hh S C (E.missed C.d) z (s.win z) =
        flexGap hh S C.player (excluded E) z (s.win z) ∧
        ENNReal.ofReal (towards (w z) (flexEvent hh S C (E.missed C.d) z (s.win z))) ≤
          leaves (m z) (q z) d * gain s w (fun l ↦ flexEvent hh S C (label gates l)) z := by
  obtain ⟨D',v,sz,served,sub,thin⟩ := greedy cover pm pq
    (flexWeights hh S C.player) b (amount_poly d pl) s (position C.d)
  obtain ⟨E,Y,eq,good,low⟩ := bound (flexScore hh S C.player)
    (flex_add hh S C.player) served pm pq R d H size s (position C.d) w
  let X : Trial m q (widthAt D' R d) d := ⟨s,position C.d,w,Y⟩
  let pn := widthAt_poly D' pm pq R d
  let gates := check pm pq pn X
  have valid := flex_valid (flex_before C s gates)
    (flex_set pm pq pn X (fits_here good) sub thin C.fast)
  refine ⟨E,gates,?_,valid,fun z ↦ ?_⟩
  · funext z
    rw [eq,widthAt,sz]
    rfl
  obtain ⟨event,gap⟩ := flex_first (hh := hh) (S := S) C E z (s.win z)
  refine ⟨event.symm.trans gap,?_⟩
  rw [← event,← flex_score]
  have same : gain s w (fun l ↦ flexGap hh S (flex_family C s gates l) (vote m)) z =
      ENNReal.ofReal (rate X (flexScore hh S C.player) z) :=
    flex_gain pm pq pn X good C.player z
  rw [same,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (low z)

theorem raw_outputs (C : RawCase P bits m q) (cover : Covers D u) (b R d : Nat)
    (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (s : Schedule q) (w : Nat → Bool) :
    ∃ (E : Library m q) (gates : Gates m q d),
      E.size = budget D L b R d ∧ RawValid hh S H u b L s C.d (raw_family C s gates) ∧
      ∀ z, rawEvent hh S C (E.missed C.d) z (s.win z) =
        rawGap hh S C.player q (excluded E) z (s.win z) ∧
        ENNReal.ofReal (towards (w z) (rawEvent hh S C (E.missed C.d) z (s.win z))) ≤
          leaves (m z) (q z) d * gain s w (fun l ↦ rawEvent hh S C (label gates l)) z := by
  obtain ⟨D',v,sz,served,sub,thin⟩ := greedy cover pm pq
    (rawWeights hh S C.player q) b (amount_poly d pl) s (position C.d)
  obtain ⟨E,Y,eq,good,low⟩ := bound (rawScore hh S C.player q)
    (raw_add hh S C.player q) served pm pq R d H size s (position C.d) w
  let X : Trial m q (widthAt D' R d) d := ⟨s,position C.d,w,Y⟩
  let pn := widthAt_poly D' pm pq R d
  let gates := check pm pq pn X
  have valid := raw_valid (raw_before C s gates)
    (raw_set pm pq pn X (fits_here good) sub thin C.fast)
  refine ⟨E,gates,?_,valid,fun z ↦ ?_⟩
  · funext z
    rw [eq,widthAt,sz]
    rfl
  obtain ⟨event,gap⟩ := raw_first (hh := hh) (S := S) C E z (s.win z)
  refine ⟨event.symm.trans gap,?_⟩
  rw [← event,← raw_score]
  have same : gain s w (fun l ↦ rawGap hh S (raw_family C s gates l) q (vote m)) z =
      ENNReal.ofReal (rate X (rawScore hh S C.player q) z) :=
    raw_gain pm pq pn X good C.player z
  rw [same,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (low z)

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
