module

public import Proofs.BeeKEM.Security.LiveAgreementRun
public import Proofs.BeeKEM.Security.OracleRoundTripReliable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge Wide Batch.Path
open Wide.Correct (Good good_root in_range_of_queries)
open Oracle.RandomBits
open MeasureTheory
open scoped ENNReal

variable {P : Suite} {m q h n : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {x : Draw P m q h}

def Universal (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P m q h) : Prop :=
  let D := generate m q h hh K e
  ∀ (f : Transform (Draw P m q h) n) (A : Player P n m), Game.QueryBound A (q+1) →
    ∀ k t w, Sound D f (D.derived f).game k (x,t) w A

theorem Universal.original {hh : 0 < h} (ok : Universal hh K e x)
    {A : Player P n m} (lim : Game.QueryBound A (q+1)) (k : Nat)
    (t : Nat → Bits n) (w : Nat → Bool) :
    let D := generate m q h hh K e
    Sound D Data.unchanged D.controller.source.game k (x,t) w A := by
  intro D
  rw [← D.original]
  exact ok _ _ lim k t w

theorem calls (hh : 0 < h) (valid : Valid K x) (good : Good x)
    (room : Nat.clog 2 (q+2) ≤ h) {A : Player P n m} (lim : Game.QueryBound A (q+1))
    (k : Nat) (t : Nat → Bits n) (w : Nat → Bool) :
    let D := generate m q h hh K e
    ∀ c ∈ (D.controller.final A k w (x,t)).calls, c.ok := by
  intro D c hc
  let y := D.controller.final A k w (x,t)
  obtain ⟨i,mem,call⟩ := List.mem_flatMap.mp hc
  have hi : i ∈ y.seen := (Finset.mem_sort _).mp mem
  change c ∈ (y.ops i).checks y.keys (y.net.materialize (y.net.dag.past i)) at call
  cases eq : y.ops i with
  | update u τ =>
    obtain ⟨height,bound⟩ := in_range_of_queries (D := D) (k := k) lim room (x,t) w i hi u τ eq
    have src := D.final_peer_sources k (x,t) w A hi eq
    have keys : y.keys = K := (D.final_sourced k (x,t) w A).1
    rw [eq,D.final_tape k (x,t) w A hi eq,keys] at call
    exact good_root hh valid good src (materialize_fits _ _).perfect height bound c call
  | _ => simp [eq,Action.checks] at call

theorem universal (hh : 0 < h) (valid : Valid K x) (good : Good x)
    (room : Nat.clog 2 (q+2) ≤ h) : Universal hh K e x := by
  unfold Universal
  intro D f A lim k t w
  apply derived
  rw [D.adapt_final]
  exact calls hh valid good room (D.adapt_bound f k x w lim) k t w

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit}

theorem failure (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (root : RoundTrip.Marginal S) (room : Nat.clog 2 (q+2) ≤ h) (m : Nat) :
    draws S m q h {x | ¬ Universal hh K e x} ≤
      (((q+1)*h*count m q h : Nat) : ℝ≥0∞) * RoundTrip.actualError S := by
  refine le_trans (measure_mono_ae ?_) (RoundTrip.bad root m q h)
  exact (Wide.valid S m q h v).mono fun _ ok err good ↦ err (universal hh ok good room)

end Proofs.BeeKEM.Security.Live.Agreement
