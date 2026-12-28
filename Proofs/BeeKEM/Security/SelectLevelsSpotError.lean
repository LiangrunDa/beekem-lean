module

public import Proofs.BeeKEM.Security.SelectLevelsSpotFit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "ε" => repeats S m q h
local notation "prob" => originalRate hh K e f k A S

open Registration

namespace Nearby

variable (i : Slot q)

open Mixed (Seed)

variable {L W R : Nat} {C : Deck m q h L} {ref : Fin W → Seed m q h}
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ c : Target.Choice m q, i = c.2.2.1 ∧ ∀ tags, Target.Before c (A tags))

include limit room locked in
theorem switch_error (rich : C.Rich ref R) (test : Transcript (User m) → Cost.Tick Bool)
    (on : Bool) (p : Transcript (User m) → Prop)
    (ok : ∀ t, RealLog q hh k t → (p t ↔ Deck.excluded ref k R i test on t)) :
    ENNReal.ofReal |diff ((C.switched hh k R i test on).missedRate hh K e f k A i S) -
      diff (prob (fun _ ↦ p))| ≤ Registration.active n ε + Registration.active n ε := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  by_cases zero : n = 0
  · rw [diff_empty hh K e f k A S _ zero,diff_empty hh K e f k A S _ zero]
    simp [Registration.active,zero]
  simp only [Registration.active,ite_eq_right zero]
  apply error_of_iff hh K e f k A S
  intro b v inj
  exact (ok _ (real_endpoint hh K e f k A limit room b v inj)).trans
    (Deck.switched_iff rich hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _)
      room inj test on).symm

end Nearby

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
