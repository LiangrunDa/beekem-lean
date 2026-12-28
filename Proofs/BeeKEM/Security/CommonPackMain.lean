module

public import Proofs.BeeKEM.Security.CommonPackFamily
public import Proofs.BeeKEM.Security.CommonAutoTestBound
public import Proofs.BeeKEM.Security.GrowthScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Residual

variable {J : Series m q L M} {C : Nat → Nat} {R : Decoders P bits m q h L B}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pc : PolyBound C) (positive : ∀ z, 0 < M z) (size : ∀ z, B z = M z * C z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z+2) < h z)

include v pm pq ph pc positive size fixed small room

theorem raw_one {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ Public.Reads use (A z))
    (ok : ∀ z k, 1 ≤ k → Conforms (R z k)
      (active (J z k) (hh z) (plain (e z)) (fill z) (fun _ ↦ A z) (pad z)))
    (G : OriginalGames m q h B S e) (fit : G.Runs (rawPlans J R hh fill pad e A)) :
    Close (rawTotal m q h hh K e S A) (rawPart q (rules J) hh K e S A) ∧
      Reliable m q h hh K e S A := by
  have tests := G.small v pm pq ph fit
    (fun z k hk j b ↦ aligned (J z k) (R z k) (hh z) (fill z) (pad z)
      (finProdFinEquiv.symm j).2 b (ok z k hk) (finProdFinEquiv.symm j).1)
    (fun _ _ _ _ _ ↦ rfl)
  exact raw_of_tests v pm pq ph pc positive size fixed small limit room valid ok tests

theorem flex_one {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ ∀ t, Public.Reads use (A z t))
    (ok : ∀ z k, 1 ≤ k → Conforms (R z k)
      (active (J z k) (hh z) (derived (enc z)) (fill z) (A z) (pad z)))
    (G : DerivedGames m q h S enc) (fit : G.Runs (flexPlans J R hh fill pad enc A)) :
    Close (flexTotal hh K e S A enc decode) (flexPart (rules J) hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode :=
  flex_of_tests parse v pm pq ph pc positive size fixed small limit room valid G.uniformKey ok
    (G.small v pm pq ph fit)

theorem raw_main {A : Actors P bits m}
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ Public.Reads use (A z))
    (ok : ∀ z k, 1 ≤ k → Conforms (R z k)
      (active (J z k) (hh z) (plain (e z)) (fill z) (fun _ ↦ A z) (pad z)))
    (G : OriginalGames m q h B S e) (fit : G.Runs (rawPlans J R hh fill pad e A))
    (rest : UniformSmall (magnitude (rawPart q (rules J) hh K e S A))) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  have sol := raw_one v pm pq ph pc positive size fixed small room limit valid ok G fit
  have ki := sol.1.transfer rest
  exact ⟨ki,sol.2,Growth.raw_score ⟨ki,sol.2⟩⟩

theorem flex_main {A : Derived.Actors P bits m q}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (valid : ∀ z k, 1 ≤ k → ∃ use, Sound (J z k) use ∧ ∀ t, Public.Reads use (A z t))
    (ok : ∀ z k, 1 ≤ k → Conforms (R z k)
      (active (J z k) (hh z) (derived (enc z)) (fill z) (A z) (pad z)))
    (G : DerivedGames m q h S enc) (fit : G.Runs (flexPlans J R hh fill pad enc A))
    (rest : UniformSmall (magnitude (flexPart (rules J) hh K e S A enc decode))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  have sol := flex_one v pm pq ph pc positive size fixed small room parse limit valid ok G fit
  have ki := sol.1.transfer rest
  exact ⟨ki,sol.2,Growth.flex_score ⟨ki,sol.2⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
