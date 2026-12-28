module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenHard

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

theorem bit_rate {U : Suite} {l v n w : Nat} (hl : 0 < l)
    [MeasurableSpace U.PK] [MeasurableSpace U.SK] [MeasurableSpace U.DK] [MeasurableSpace U.Coins]
    (K : Keys U) (e : U.SK ↪ Bits n) (f : Transform (Draw U v w l) n)
    (A : Derived.Tagged U n v w) (D : Sources U Unit) (k : Nat) (i : Slot w)
    (valid : ∀ b ω,
      let t := Endpoint.run (generate v w l hl K e) f (fun x ↦ A (Derived.tags x)) k b ω
      t.guess = true → Screen.Accept k i.val t) :
    Groups.publicRate hl K e f k A D (Screen.Accept k i.val) =
      Groups.publicRate hl K e f k A D (fun t ↦ t.guess = true) := by
  funext bit
  apply congrArg (law (draws D v w l) (uniform n)).real
  apply Set.ext
  intro ω
  exact ⟨fun yes ↦ yes.1.2,valid bit ω⟩

def vote (m : Nat → Nat) : PublicEvent m := fun _ _ t ↦ t.guess = true

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

theorem FlexHard.vote_eq {T : FlexCase P bits m q} (hard : FlexHard hh S s b T) (z : Nat) :
    flexKI S hh T.player z (s.win z) =
      magnitude (flexEvent hh S T (vote m)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  simp only [Phase.Private.flex_eq,magnitude,flex_tail_zero,flexTail,cap,Wallet.tailRate_zero]
  have eq := bit_rate (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T.player 0 z) (S.S z) (s.win z) (T.d z).2.2.1
    (fun bit ω yes ↦ (hard.1 z bit ω yes).1)
  rw [eq]
  rfl

theorem RawHard.vote_eq {A : RawCase P bits m q} (hard : RawHard hh S s b A) (z : Nat) :
    rawKI S hh A.player q z (s.win z) =
      magnitude (rawEvent hh S A (vote m)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  simp only [Phase.Private.raw_eq,magnitude,raw_tail_zero,rawTail,cap,Wallet.tailRate_zero]
  have eq := bit_rate (hh z) (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) (s.win z) (A.d z).2.2.1
    (fun bit ω yes ↦ (hard.1 z bit ω yes).1)
  rw [eq]
  rfl

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
