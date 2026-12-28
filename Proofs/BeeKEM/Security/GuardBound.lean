module

public import Proofs.BeeKEM.Security.GuardReduction
public import Proofs.BeeKEM.Security.LiveGuardCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable {K : Keys P} {S : Sources P Unit} {tail : Fork.Tail P n}
    {e : P.SK ↪ Bits n} {k : Nat}

def Ready (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat) (tail : Fork.Tail P n)
    (x : Draw P q) : Prop :=
  ∀ (i : Slot q) (u : Bool) (r : Earlier i), ReadyChoice K e k x u i r tail

section
variable [Countable P.PK] [MeasurableSingletonClass P.PK]
    [Countable P.SK] [MeasurableSingletonClass P.SK]
    [Countable P.Coins] [MeasurableSingletonClass P.Coins]

theorem realizes_ready (v : Two.Consistent S K) (fill : P.SK)
    (ok : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1))
    (prior : ∀ᵐ x ∂draws S q, Ready K e k tail x) :
    Realizes S (programs e fill (Series.player tail) k q) K e (Series.player tail) k := by
  intro i u r
  have resampled := (world_preserving S u r v).quasiMeasurePreserving.ae
    ((valid S q v).and prior)
  have side := (side_preserving S i).quasiMeasurePreserving.ae (valid S q v)
  exact (resampled.and side).mono fun x h t z b ↦
    event_ready e k fill h.1.1 h.2 ok queries (h.1.2 i u r) b t z

theorem realizes (v : Two.Consistent S K) (fill : P.SK)
    (ok : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1))
    (cover : ∀ u, Series.CoveredQueries u tail) :
    Realizes S (programs e fill (Series.player tail) k q) K e (Series.player tail) k :=
  realizes_ready v fill ok queries (ae_of_all _ fun x i u r ↦
    ready_covered K e k u i r x ok (cover u))

end

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem bound (v : Two.Consistent S K) (fill : P.SK)
    (ok : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1))
    (cover : ∀ u, Series.CoveredQueries u tail) (e : P.SK ↪ Bits n) (k : Nat) :
    let A := Series.player tail
    (generate q K e).controller.source.game.ki (law (draws S q) (uniform n)) A k ≤
      factor q * cost S (programs e fill A k q) :=
  reduce v (realizes v fill ok queries cover) ok queries

end Proofs.BeeKEM.Security.Live.Repeated.Guard
