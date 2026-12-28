module

public import Proofs.BeeKEM.Security.CommonAutoFan
public import Proofs.BeeKEM.Security.CommonAutoGames
public import Proofs.BeeKEM.Security.CommonRouteFan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable (U : Tagged P X bits m q L) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (fill : ∀ z, (P z).SK)
    (g : ∀ z, MapKey (P z) (bits z))

local notation "G" => fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z)

def ExceptionsRare : Prop := UniformSmall fun z k ↦
  draws (S z) (m z) (q z) (h z)
    {x | ¬ covered (U.menu z k) (all (m z)) k (U.initial z k) (U.look z k) (G z) (f z) (A z) x}

def ScoreRare : Prop := UniformSmall fun z k ↦
  law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))
    (scoring (U.menu z k) k (U.initial z k) (U.look z k) (G z) (f z) (A z))

theorem of_checked (ok : ∀ z k, 1 ≤ k →
    Checked (U.menu z k) (all (m z)) k (U.initial z k) (U.look z k) (G z) (f z) (A z) (S z)) :
    ExceptionsRare U hh K e S f A := by
  refine ⟨_, Negligible.zero, fun z k hk ↦ le_of_eq (measure_eq_zero_iff_ae_notMem.mpr ?_)⟩
  exact (ok z k hk).mono fun _ h ↦ not_not.mpr h

theorem score_of_low (low : Low U hh K e S f A) : ScoreRare U hh K e S f A := by
  apply UniformSmall.mono low
  intro z k _
  exact measure_mono fun _ h ↦ h.2

theorem valid_scripts :
    Route.Valid (paths U.designs (scripts U hh A fill g)) (spread U.designs) S A :=
  Adaptive.valid fun z k _ ↦ supports (U.menu z k) (all (m z)) k (U.initial z k)
    (fun t ↦ opening (U.initial z k t) (U.look z k t) (A z t))
    (A z) (hh z) (fill z) (g z) (S z) (fun _ ↦ read_all _)

theorem rare_scripts (v : Dual.Consistent K S) (matchKey : ∀ z, Matches (g z) (e z) (f z))
    (rare : ExceptionsRare U hh K e S f A) :
    Rare (paths U.designs (scripts U hh A fill g)) (spread U.designs) hh K e S f A := by
  apply UniformSmall.mono rare
  intro z k _
  apply measure_mono_ae
  filter_upwards [Wide.valid (S z) (m z) (q z) (h z) (v z)] with x ok
  intro hit yes
  exact (outside_iff (U.menu z k) (all (m z)) k (U.initial z k) (U.look z k)
    (f z) (A z) (hh z) (fill z) (g z) (matchKey z) ok).mpr yes hit
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem of_score {d : Nat → Nat} (pd : PolyBound d)
    (limit : ∀ z, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
      Public.Branching (A z (Derived.tags x)) (d z))
    (rare : ScoreRare U hh K e S f A) : ExceptionsRare U hh K e S f A := by
  apply (UniformSmall.mul_poly rare pd).mono
  intro z k _
  exact omitted_bound _ _ _ _ _ _ _ _ (limit z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
