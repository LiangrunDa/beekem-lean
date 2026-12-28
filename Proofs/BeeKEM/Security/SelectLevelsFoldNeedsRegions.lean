module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsFilter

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

open OperationTrace (Locked Heavy errors flip middle)
open Cutoff (FlexGuess RawGuess Enforces scored)
open FinalTests (both negate)

variable {t : Transcript (User (m z))} {D : Library m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {e : Region m q}
include room ok

theorem flex_regions (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    (E : Target.Selectors m q → Library m q)
    (sub : Sub (fun d ↦ spare (E d) d) e) (yes : Sub e scored) :
    Target.FlexTest hh S m q ↔ FlexOn (m := m) (q := q) hh S forced ∧ FlexOn hh S e := by
  refine ⟨fun all ↦ ⟨flex_on all sub_scored,flex_on all yes⟩,?_⟩
  rintro ⟨hard,thin⟩ d σ A fast before
  let C : FlexCase P bits m q := ⟨σ,d,A,fast,before⟩
  apply flex_small pm pq room ok sec C (E d)
  intro w
  have x := hard.filter pq (e := forced) (fun _ _ _ _ _ good ↦ good) sub_scored C w
    (forces pm pq d)
  have y := thin.filter pq sub yes C w (spares pm pq (E d) d)
  refine (x.add y).mono (fun z ↦ ?_)
  rw [flex_rate pm pq (E d) w C z]
  simp only [magnitude,flex_add,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

theorem flex_heavy (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (D : Library m q) (pL : PolyBound L) :
    Target.FlexTest hh S m q ↔ FlexOn (m := m) (q := q) hh S forced ∧ FlexOn hh S (fun d ↦ large D d L) :=
  flex_regions pm pq room ok sec _ (sub_large pq pL) large_scored

theorem raw_regions (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    (E : Target.Selectors m q → Library m q)
    (sub : Sub (fun d ↦ spare (E d) d) e) (yes : Sub e scored) :
    Target.RawTest hh S m q ↔ RawOn (m := m) (q := q) hh S forced ∧ RawOn hh S e := by
  refine ⟨fun all ↦ ⟨raw_on all sub_scored,raw_on all yes⟩,?_⟩
  rintro ⟨hard,thin⟩ d σ A fast before
  let C : RawCase P bits m q := ⟨σ,d,A,fast,before⟩
  apply raw_small pm pq room ok sec out C (E d)
  intro w
  have x := hard.filter pq (e := forced) (fun _ _ _ _ _ good ↦ good) sub_scored C w
    (forces pm pq d)
  have y := thin.filter pq sub yes C w (spares pm pq (E d) d)
  refine (x.add y).mono (fun z ↦ ?_)
  rw [raw_rate pm pq (E d) w C z]
  simp only [magnitude,raw_add,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

theorem raw_heavy (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (D : Library m q) (pL : PolyBound L) :
    Target.RawTest hh S m q ↔ RawOn (m := m) (q := q) hh S forced ∧ RawOn hh S (fun d ↦ large D d L) :=
  raw_regions pm pq room ok sec out _ (sub_large pq pL) large_scored

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
