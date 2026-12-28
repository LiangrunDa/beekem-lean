module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderReader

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

abbrev Flags (m : Nat → Nat) := ∀ z, Instant.Rule (User (m z))

def Flex (p : Flags m) (T : Tagged P bits m q σ r) :=
  ∀ z i tags, Instant.Ordered (p z) (flexPlayer T i z tags)

def Raw (p : Flags m) (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) :=
  ∀ z i, Instant.Ordered (p z) (rawPlayer q A i z)

variable {p : Flags m} {T : Tagged P bits m q σ r}
    {A : Phase.Private.Original P bits m σ r}

theorem flex_of_fixed {T : Tagged P bits m q σ (fun _ ↦ 0)} (fixed : Immediate.FlexFixed T) :
    ∃ p, Flex p T := by
  obtain ⟨p,yes⟩ := fixed
  refine ⟨p,fun z i tags ↦ ?_⟩
  have eq : fix T i z = fix T 0 z := congrArg (fun j ↦ (T z j).value)
    (by apply Fin.ext; simp [Phase.Private.count]; omega)
  unfold flexPlayer Actor.tagged
  rw [eq]
  exact (yes z tags).ordered

theorem raw_of_fixed {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}
    (fixed : Immediate.RawFixed q A) : ∃ p, Raw p q A := by
  obtain ⟨p,yes⟩ := fixed
  refine ⟨p,fun z i ↦ ?_⟩
  have eq : fix A i z = fix A 0 z := congrArg (fun j ↦ (A z j).value)
    (by apply Fin.ext; simp [Phase.Private.count]; omega)
  unfold rawPlayer Actor.originals
  rw [eq]
  exact (yes z).ordered

theorem Flex.stage (ok : Flex p T) (k : Nat) : Flex p (Single.flex T k) := by
  intro z i t
  unfold flexPlayer Actor.tagged fix
  simp only [Single.flex, Phase.Meter.marked_value]
  let e := (Window.Extra.unpack r (coins bits q) z (i % Phase.Private.count
    (Window.Extra.width r (coins bits q)) z)).1
  have go := ok z e.val t
  unfold flexPlayer Actor.tagged at go
  rw [fix_eq] at go
  exact go.stage _ _ _

theorem Raw.stage (ok : Raw p q A) (k : Nat) : Raw p q (Single.raw q A k) := by
  intro z i
  unfold rawPlayer Actor.originals fix
  simp only [Single.raw,Phase.Meter.staged_value]
  let e := (Window.Extra.unpack r (coins bits q) z (i % Phase.Private.count
    (Window.Extra.width r (coins bits q)) z)).1
  have go := ok z e.val
  unfold rawPlayer Actor.originals at go
  rw [fix_eq] at go
  exact go.stage _ _ _

theorem Flex.pin (ok : Flex p T) (s : Nat → Nat) (j : ∀ z, Fin (Phase.Private.count r z)) :
    Flex p (Single.pin s T j) := by
  intro z i tags
  unfold flexPlayer Actor.tagged
  rw [pin_fix]
  exact ok _ _ _

theorem Raw.pin (ok : Raw p q A) (s : Nat → Nat) (j : ∀ z, Fin (Phase.Private.count r z)) :
    Raw p q (Single.pin s A j) := by
  intro z i
  unfold rawPlayer Actor.originals
  rw [pin_fix]
  exact ok _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
