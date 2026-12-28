module

public import Proofs.BeeKEM.PPT.Frontier.CensusTotal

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

open Records.Digits (full)
open After (OnAccept missed)

open Levels.Online

variable {d : Nat}

include b hk se room small

variable {Y : Census.Shelf P m q r}

theorem FlexClient.census_iff (client : FlexClient (channel S W m) W T) (d : Nat)
    (fast : Census.Fast S Y) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Census.balance S T (Census.change Y T) (Census.cheap m q d))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  exact (Census.close d b hk se client fast).iff_small

theorem FlexClient.mixed_iff (client : FlexClient (channel S W m) W T) (d : Nat)
    (fast : Census.Fast S Y) :
    FlexSecure hh S T ↔ UniformSmall (magnitude (Census.mixed S T (Census.cheap m q d) Y)) := by
  rw [Census.mixed_eq]
  exact client.census_iff b hk se room small d fast

theorem FlexClient.secure_of_approx (client : FlexClient (channel S W m) W T)
    (ok : Census.Approximates S T) : FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [HeightGuard.iff_ki room small p,
    flex_ki_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) T, Phase.Private.flex_eq]
  exact Census.tiny b hk se client ok

theorem FlexClient.secure_of_contrast (client : FlexClient (channel S W m) W T)
    (fast : Census.Fast S Y)
    (ok : ∀ᶠ z in Filter.atTop, Census.Agrees S T (Census.change Y T) (Census.cheap m q d) z) :
    FlexSecure hh S T :=
  client.secure_of_approx b hk se room small (Census.of_equal fast ok)

theorem FlexClient.secure_of_cells (client : FlexClient (channel S W m) W T)
    (fast : Census.Fast S Y)
    (ok : Paths.SmallBias (Census.Checks S T Y (Census.cheap m q d))) : FlexSecure hh S T :=
  (client.census_iff b hk se room small d fast).mpr
    (Census.cells_small (bounded p.size.queries) ok)

theorem FlexClient.secure_of_equal_cells (client : FlexClient (channel S W m) W T)
    (ok : ∀ᶠ z in Filter.atTop,
      Census.Equal S T (Census.blank S m q r) (Census.cheap m q d) z) : FlexSecure hh S T :=
  client.secure_of_cells b hk se room small (Census.fast_blank p) (Census.equal_small ok)

theorem Machine.census_iff (a : Machine.Program) (d : Nat) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) ↔
      UniformSmall (magnitude (Census.balance S (Machine.tagged a (channel S W m) W q r)
        (Census.change (Census.blank S m q r) (Machine.tagged a (channel S W m) W q r))
        (Census.cheap m q d))) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).census_iff
    b hk se room small d (Census.fast_blank p)

theorem Machine.secure_of_equal_cells (a : Machine.Program)
    (ok : ∀ᶠ z in Filter.atTop, Census.Equal S (Machine.tagged a (channel S W m) W q r)
      (Census.blank S m q r) (Census.cheap m q d) z) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  (Machine.tagged_client (ch := channel S W m) p.size.members (fun _ ↦ rfl) a W q r).secure_of_equal_cells
    b hk se room small ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
