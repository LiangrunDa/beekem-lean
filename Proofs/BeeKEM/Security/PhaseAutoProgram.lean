module

public import Proofs.BeeKEM.Security.PhaseAutoScale
public import Proofs.BeeKEM.Security.CommonAutoTestBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable {m q h N L : Nat → Nat}

theorem raw_shape (J : Cuts q N) (U : Basic P X bits m q N L)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (A : Actors P bits m) (b : Bool) (z k : Nat) :
    ∀ j c, let D := rawTests J U hh e fill pad A b z k j c
           D.Aligned ∧ D.encode = e z := by
  intro j c
  rw [rawTests]
  obtain ⟨d,t,eq⟩ := collect_apply
    (fun d ↦ raw (U.menu z k d) k (U.initial z k d ()) (U.look z k d ()) (hh z)
      (e z) (fill z) (pad z) (stage (J z) k d (A z)) b) j
  rw [eq]
  cases b <;> exact ⟨Route.aligned _ _ _ _ _ _ _ _ _ _,rfl⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual (magnitude)
open Wide.Select.Lottery (small_add)

variable (J : Cuts q N) {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include v pm pq ph

theorem raw_small (U : Basic P X bits m q N L) {A : Actors P bits m}
    (G : OriginalGames m q h (width bits q N L) S e) (b : Bool)
    (fit : G.Runs (rawTests J U hh e fill pad A b)) :
    UniformSmall (magnitude (rawTerm (rawTests J U hh e fill pad A) S b)) := by
  have test := OriginalGames.small v pm pq ph G fit
    (fun z k _ j c ↦ (raw_shape J U hh e fill pad A b z k j c).1)
    (fun z k _ j c ↦ (raw_shape J U hh e fill pad A b z k j c).2)
  exact small_add (small_add test.keys test.cipher) test.final

theorem flex_small (U : Tagged P X bits m q N L)
    {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    (G : DerivedGames m q h S enc) (b : Bool)
    (fit : G.Runs (L := width bits q N L) (flexTests J U hh enc fill pad A b)) :
    UniformSmall (magnitude (flexTerm (flexTests J U hh enc fill pad A) S b)) := by
  have test := DerivedGames.small v pm pq ph G fit
  exact small_add test.keys test.cipher

end Proofs.BeeKEM.Security.Live.Phase.Auto
