module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchDyad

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

namespace Matching

theorem absent {U : Suite} {l u N v : Nat} (hl : 0 < l)
    [MeasurableSpace U.PK] [MeasurableSpace U.SK] [MeasurableSpace U.DK] [MeasurableSpace U.Coins]
    (K : Keys U) (e : U.SK ↪ Bits N) (f : Transform (Draw U u v l) N)
    (B : Derived.Tagged U N u v) (D : Sources U Unit) (i : Slot v)
    (no : ∀ b ω, ¬ Game.Accept 1 true
      (Endpoint.run (generate u v l hl K e) f (fun x ↦ B (Derived.tags x)) 1 b ω)) :
    diff (Groups.publicRate hl K e f 1 B D (Screen.Accept 1 i.val)) = 0 := by
  have le := Replay.diff_le_mass hl K e f 1 B D (Screen.Accept 1 i.val)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ (fun b ω yes ↦ no b ω yes.1)] at le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le)) (abs_nonneg _))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_solo {c : Restricted.TaggedSet P bits m q Fixed} {j : Tokens m q}
    (cert : FlexMarked hh S c.val j)
    {z : Nat} (solo : m z = 0) : flexKI S hh c.val.C.player z 1 = 0 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have cap : clipped q z 1 = 1 := min_eq_left (by omega)
  simp only [Phase.Private.flex_eq,magnitude,flex_tail_zero,flexTail,cap,Wallet.tailRate_zero]
  have pair (b ω) := paired (j := j) (d := c.val.C.d) (show m z ≤ 1 by omega) c.property
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer c.val.C.player 0 z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix c.val.C.player 0) z (Derived.tags x))
    (fun x ↦ c.val.ordered z 0 (Derived.tags x)) b ω (cert z b ω)
  have eq := absent (hh z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer c.val.C.player 0 z) (S.S z) (c.val.C.d z).2.2.1
    (fun b ω good ↦ (pair b ω good).dual.ne' solo)
  rw [eq,abs_zero,ENNReal.ofReal_zero]

theorem flex_eventually (solo : ∃ l, ∀ z ≥ l, m z = 0) :
    Restricted.FlexSingle hh S m q Fixed := by
  obtain ⟨l,small⟩ := solo
  intro c _ cert d
  exact ⟨l,fun z hz ↦ by simp [flex_solo cert (small z hz)]⟩

theorem raw_solo {c : Restricted.PlainSet P bits m q Fixed} {j : Tokens m q}
    (cert : RawMarked hh S c.val j)
    {z : Nat} (solo : m z = 0) : rawKI S hh c.val.C.player q z 1 = 0 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have cap : clipped q z 1 = 1 := min_eq_left (by omega)
  simp only [Phase.Private.raw_eq,magnitude,raw_tail_zero,rawTail,cap,Wallet.tailRate_zero]
  have pair (b ω) := paired (j := j) (d := c.val.C.d) (show m z ≤ 1 by omega) c.property
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
    (fun _ ↦ rawPlayer q c.val.C.player 0 z)
    (fun _ ↦ Actor.originals_limit q (fix c.val.C.player 0) z)
    (fun _ ↦ c.val.ordered z 0) b ω (cert z b ω)
  have eq := absent (hh z) (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q c.val.C.player 0 z) (S.S z) (c.val.C.d z).2.2.1
    (fun b ω good ↦ (pair b ω good).dual.ne' solo)
  rw [eq,abs_zero,ENNReal.ofReal_zero]

theorem raw_eventually (solo : ∃ l, ∀ z ≥ l, m z = 0) :
    Restricted.RawSingle hh S m q Fixed := by
  obtain ⟨l,small⟩ := solo
  intro c _ cert d
  exact ⟨l,fun z hz ↦ by simp [raw_solo cert (small z hz)]⟩

end Matching

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
