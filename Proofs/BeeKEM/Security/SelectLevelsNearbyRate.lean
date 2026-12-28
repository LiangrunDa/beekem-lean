module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyFit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "ε" => repeats S m q h
local notation "prob" => originalRate hh K e f k A S

theorem error_of_iff (p r : Draw P m q h → Transcript (User m) → Prop)
    (ok : ∀ b v, Function.Injective (table v.1) →
      (v ∈ Endpoint.actual D f B k p b ↔ v ∈ Endpoint.actual D f B k r b)) :
    ENNReal.ofReal |diff (prob r) - diff (prob p)| ≤ ε + ε := by
  have le := signed hh K e f k A S p r (fun _ _ ↦ False) fun b v inj ↦
    ⟨(ok b v inj).mp,fun hit ↦ Or.inl ((ok b v inj).mpr hit)⟩
  have empty (b : Bool) : prob (fun _ _ ↦ False) b = 0 := measureReal_empty
  rwa [mass_zero empty,add_zero] at le

namespace Nearby

open Mixed (Seed)

variable {L W R : Nat} {C : Deck m q h L} {ref : Fin W → Seed m q h}
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ c : Target.Choice m q, i = c.2.2.1 ∧ ∀ tags, Target.Before c (A tags))

include limit room locked in
theorem error_le (rich : C.Rich ref R) :
    ENNReal.ofReal |diff ((C.groups hh k R i).missedRate hh K e f k A i S) -
      diff (prob (fun _ ↦ pending ref k R i))| ≤ ε + ε := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  exact error_of_iff hh K e f k A S _ _ fun b v inj ↦
    (Deck.omitted_iff rich hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj).symm

end Nearby

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
