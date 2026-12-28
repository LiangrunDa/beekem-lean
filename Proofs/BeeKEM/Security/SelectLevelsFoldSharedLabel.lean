module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedClassify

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

def label (gates : Gates m q d) (l : Label d) : PublicEvent m :=
  fun z k t ↦ t.guess = true ∧ ((gates l).run z k t).value = true

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

theorem flex_label (C : FlexCase P bits m q) (s : Schedule q) (gates : Gates m q d)
    (l : Label d) (z : Nat) :
    flexGap hh S (flex_family C s gates l) (vote m) z (s.win z) =
      flexEvent hh S C (label gates l) z (s.win z) := by
  simp only [flexGap,Forecast.fixed_mean,flexEvent]
  apply congrArg diff
  funext bit
  apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
  simp only [flex_family,FinalTests.flex_player]
  exact EndFilter.selected (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer C.player 0 z (Derived.tags x)) ((gates l).run z (s.win z))
    (s.win z) (p := fun t ↦ t.guess = true) (fun _ h ↦ h) bit

theorem flex_score (C : FlexCase P bits m q) (s : Schedule q) (w : Nat → Bool)
    (gates : Gates m q d) (z : Nat) :
    gain s w (fun l ↦ flexGap hh S (flex_family C s gates l) (vote m)) z =
      gain s w (fun l ↦ flexEvent hh S C (label gates l)) z := by
  simp only [gain,flex_label]

theorem raw_label (C : RawCase P bits m q) (s : Schedule q) (gates : Gates m q d)
    (l : Label d) (z : Nat) :
    rawGap hh S (raw_family C s gates l) q (vote m) z (s.win z) =
      rawEvent hh S C (label gates l) z (s.win z) := by
  simp only [rawGap,Forecast.fixed_mean,rawEvent]
  apply congrArg diff
  funext bit
  apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
  simp only [raw_family,FinalTests.raw_player]
  exact EndFilter.selected (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ rawPlayer q C.player 0 z) ((gates l).run z (s.win z))
    (s.win z) (p := fun t ↦ t.guess = true) (fun _ h ↦ h) bit

theorem raw_score (C : RawCase P bits m q) (s : Schedule q) (w : Nat → Bool)
    (gates : Gates m q d) (z : Nat) :
    gain s w (fun l ↦ rawGap hh S (raw_family C s gates l) q (vote m)) z =
      gain s w (fun l ↦ rawEvent hh S C (label gates l)) z := by
  simp only [gain,raw_label]

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
