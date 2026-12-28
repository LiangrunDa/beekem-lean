module

public import Proofs.BeeKEM.Security.CommonAutoMain
public import Proofs.BeeKEM.Security.PlainScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {M : Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}

open Varying (height poly_height)

section Classes

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))

def Original (G : OriginalGames m q h L S e) (A : Actors P bits m) : Prop :=
  (∀ z, Game.QueryBound (A z) (q z+1)) ∧ ∃ (X : Nat → Type) (_ : ∀ z, Countable (X z))
    (U : Basic P X bits m q L),
      Low (lift U) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z) ∧
        G.Accepts (rawTests U hh e fill pad A)

def Exported (L : Nat → Nat) (enc : ∀ z, (P z).DK → Bits (bits z))
    (decode : ∀ z, Bits (bits z) → (P z).SK)
    (G : DerivedGames m q h S enc) (A : Derived.Actors P bits m q) : Prop :=
  (∀ z t, Game.QueryBound (A z t) (q z+1)) ∧ ∃ (X : Nat → Type) (_ : ∀ z, Countable (X z))
    (U : Tagged P X bits m q L),
      Low U hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A ∧
        G.Accepts (flexTests U hh enc fill pad A)

end Classes

variable {ε : Nat → ℝ≥0∞} (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))
    (v : Dual.Consistent K S) (pq : PolyBound q) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pq pl fixed small

theorem original (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (G : OriginalGames m q h L S e)
    (A : Actors P bits m) (ok : Original hh K e S fill pad G A) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  obtain ⟨limit,X,c,U,low,fit⟩ := ok
  exact raw_main v pm pq ph pl fixed small room U limit low G fit

theorem exported (pm : PolyBound m) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z)) (G : DerivedGames m q h S enc)
    (A : Derived.Actors P bits m q) (ok : Exported hh K e S fill pad L enc decode G A) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  obtain ⟨limit,X,c,U,low,fit⟩ := ok
  exact flex_main v pm pq ph pl fixed small room U parse limit low G fit

theorem raw_secure (G : OriginalGames (fun _ ↦ M) q (height q) L S e) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    let ok := Original (Varying.positive q) K e S fill pad G
    D.experiment.Secure ok ∧ ∀ A, ok A →
      (D.runs A).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess A) :=
  Plain.secure_full (original fill pad v pq pl fixed small (PolyBound.const M)
    (poly_height pq) (fun _ ↦ Nat.lt_succ_self _) G)

theorem flex_secure (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : DerivedGames (fun _ ↦ M) q (height q) S enc) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let ok := fun A ↦ Exported (Varying.positive q) K e S fill pad L enc decode G (Derived.actors A)
    D.Secure ok ∧ ∀ A, ok A →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode A).Correct D.law ∧
        UniformSmall (D.excess A) :=
  Derived.secure_full fun A ↦ exported fill pad v pq pl fixed small (PolyBound.const M)
    (poly_height pq) (fun _ ↦ Nat.lt_succ_self _) parse G (Derived.actors A)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
