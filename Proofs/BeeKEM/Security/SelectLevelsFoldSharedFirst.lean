module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedLabel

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

theorem first (D : Library m q) (log : Timing.Actual t.dag t.log)
    (atLog : Target.At (c z) 0 t.log) :
    (initial (D.entry z) k (position c z) t ↔ D.missed c z k t) ∧
      (initial (D.entry z) k (position c z) t ↔ excluded D z k t) := by
  have uniq (i : Slot (q z)) (yes : initial (D.entry z) k i t) : i = position c z :=
    exact_slot atLog yes.2.1.1
  constructor
  · refine ⟨fun h ↦ h.2.1,fun h ↦ ⟨log,h,?_⟩⟩
    rintro j ⟨less,hit⟩
    exact less.ne (congrArg _ (exact_slot atLog hit.1))
  have all := Storage.Branch.Cells.initial_iff (D.entry z) k t
  constructor
  · exact fun h ↦ (all.mpr ⟨_,h⟩).2
  intro h
  obtain ⟨j,yes⟩ := all.mp ⟨log,h⟩
  exact uniq j yes ▸ yes

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

theorem flex_first (C : FlexCase P bits m q) (D : Library m q) (z k : Nat) :
    let x := flexScore hh S C.player z k (initial (D.entry z) k (position C.d z))
    x = flexEvent hh S C (D.missed C.d) z k ∧
      x = flexGap hh S C.player (excluded D) z k := by
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let F : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) := (Derived.transform (S.enc z) (S.decode z))
  let A : Draw (P z) (m z) (q z) (h z) → Player (P z) (bits z) (m z) := (fun x ↦ flexPlayer C.player 0 z (Derived.tags x))
  have eq (bit : Bool) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :=
    first (k := k) D (Timing.actual_derived G k ω (fun _ ↦ bit) (A ω.1) F)
      ((C.before z 0 (Derived.tags ω.1)).run G F k ω (fun _ ↦ bit))
  simp only [flexScore,flexGap,flexEvent,Forecast.fixed_mean,Replay.localGap]
  constructor <;> apply congrArg diff <;> funext bit <;>
    apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real <;> ext ω
  · exact (eq bit ω).1
  · exact (eq bit ω).2

theorem raw_first (C : RawCase P bits m q) (D : Library m q) (z k : Nat) :
    let x := rawScore hh S C.player q z k (initial (D.entry z) k (position C.d z))
    x = rawEvent hh S C (D.missed C.d) z k ∧
      x = rawGap hh S C.player q (excluded D) z k := by
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let F : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) := Data.unchanged
  let A : Draw (P z) (m z) (q z) (h z) → Player (P z) (bits z) (m z) := (fun _ ↦ rawPlayer q C.player 0 z)
  have eq (bit : Bool) (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :=
    first (k := k) D (Timing.actual_derived G k ω (fun _ ↦ bit) (A ω.1) F)
      ((C.before z 0).run G F k ω (fun _ ↦ bit))
  simp only [rawScore,rawGap,rawEvent,Forecast.fixed_mean,Replay.localGap]
  constructor <;> apply congrArg diff <;> funext bit <;>
    apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real <;> ext ω
  · exact (eq bit ω).1
  · exact (eq bit ω).2

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
