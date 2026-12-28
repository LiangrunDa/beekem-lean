module

public import Proofs.BeeKEM.PPT.Frontier.ScreenSame

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Pieces
open Inspect (skipMirror skipMirror_fast)

variable {d : Nat → Nat} {e : Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

open Levels.Family.Disclosure
open Oracle.RandomBits (clipped_le clipped_pos)

open ScreenLog
variable {u : ScreenLog.Plan m r}

include b hk se ph room small

theorem FlexClient.secure_of_screen (client : FlexClient (channel S W m) W T)
    (fast : ScreenLog.Fast q u) (keeps : FlexKeeps S u T) {e j : Nat}
    (ideal : ScreenLog.Ideal (q := q) (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) u (flexPlayer T) (ScreenLog.Covered q e j)) :
    FlexSecure hh S T := by
  have pass := (client.screen p fast).pieces (e := e) b hk se (base_pos j) (base_time j)
    (ideal.printed keeps.stable (flex_implements S u T))
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  refine pass.mono fun z k pos ↦ ?_
  simp only [magnitude, flex_same keeps z k pos, le_refl]

theorem FlexClient.secure_of_few (client : FlexClient (channel S W m) W T)
    (fast : ScreenLog.Fast q u) (keeps : FlexKeeps S u T) {e : Nat}
    (ideal : ScreenLog.Ideal (q := q) (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) u (flexPlayer T) (Few q e)) :
    FlexSecure hh S T :=
  client.secure_of_screen b hk se ph room small fast keeps (ideal.covered keeps.stable 0)

include out

theorem RawClient.secure_of_screen (client : RawClient (channel S W m) q D)
    (fast : ScreenLog.Fast q u) (keeps : RawKeeps S q u D) {e j : Nat}
    (ideal : ScreenLog.Ideal (q := q) (Varying.positive q) S (fun _ ↦ Data.unchanged) u (fun j z _ ↦ rawPlayer q D j z) (ScreenLog.Covered q e j)) :
    RawSecure hh S D q := by
  have pass := (client.screen p fast).pieces (e := e) b hk se out (base_pos j) (base_time j)
    (ideal.printed keeps.stable (raw_implements S q u D))
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  refine pass.mono fun z k pos ↦ ?_
  simp only [magnitude, raw_same keeps z k pos, le_refl]

theorem RawClient.secure_of_few (client : RawClient (channel S W m) q D)
    (fast : ScreenLog.Fast q u) (keeps : RawKeeps S q u D) {e : Nat}
    (ideal : ScreenLog.Ideal (q := q) (Varying.positive q) S (fun _ ↦ Data.unchanged) u (fun j z _ ↦ rawPlayer q D j z) (Few q e)) :
    RawSecure hh S D q :=
  client.secure_of_screen b hk se out ph room small fast keeps (ideal.covered keeps.stable 0)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
