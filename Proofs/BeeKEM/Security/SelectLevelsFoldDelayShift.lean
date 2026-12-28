module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayTotal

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

def shift (d : Target.Selectors m q) : Target.Selectors m (expanded m q) :=
  fun z ↦ Delay.lift (d z)

theorem width (d : Target.Selectors m q) (z : Nat) :
    Primary.width (shift d) z = Primary.width d z := rfl

theorem prior (d : Target.Selectors m q) (z : Nat) :
    (shift d z).2.2.2.val = m z + 1 + 2 * (d z).2.2.2.val := rfl

variable (fill : ∀ z, (P z).SK) (s : Schedule q) (p : Flags m) (F : Immediate.Tests m)

theorem flex_room (C : FlexCase P bits m q) :
    FlexRoom (shift C.d) (Immediate.tagged fill s p F C.player) := by
  intro z j ids y
  rw [Immediate.flex_player]
  exact Delay.prepared _ _ _ _ _
    (C.before z j (ids ∘ Collect.slot (longer m q z)))
    (Actor.tagged_limit (fix C.player j) z _) y

theorem raw_room (C : RawCase P bits m q) :
    RawRoom (shift C.d) (Immediate.original fill s p F C.player) := by
  intro z j y
  rw [Immediate.raw_player]
  exact Delay.prepared _ _ _ _ _ (C.before z j) (Actor.originals_limit q (fix C.player j) z) y

theorem flex_rule (C : FlexCase P bits m q) :
    Flex p (Immediate.tagged fill s p F C.player) := by
  intro z j ids
  rw [Immediate.flex_player]
  have rule := Instant.fixed (fill z) (p z) (s.win z) (F z)
    (flexPlayer C.player j z (ids ∘ Collect.slot (longer m q z)))
  rw [flags_rule] at rule
  exact rule.ordered

theorem raw_rule (C : RawCase P bits m q) :
    Raw p (expanded m q) (Immediate.original fill s p F C.player) := by
  intro z j
  rw [Immediate.raw_player]
  have rule := Instant.fixed (fill z) (p z) (s.win z) (F z) (rawPlayer q C.player j z)
  rw [flags_rule] at rule
  exact rule.ordered

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
