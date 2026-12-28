module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorDirections

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

open MeasureTheory SingleChallenge Batch.Path
open Syntax (BatchCase)

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (world : Nat → Bool) (C : BatchCase m)

def trial (choose : (User m → P.PK) → Bool) (ω : Coins Ω (Bits n)) :=
  Public.visible ((D.derived f).game.run (strategy C choose (fun _ _ ↦ true)) k world ω)

theorem acceptance (choose : (User m → P.PK) → Bool) (ω : Coins Ω (Bits n)) (pos : 0 < k) :
    Game.Accept k true (trial D f k world C choose ω) ↔
      (choose (D.initial ω.1) = true → k ≤ C.turns) := by
  rcases ω with ⟨v,tape⟩
  rw [trial,executed]
  cases bit : choose (D.initial v)
  · obtain ⟨h,_,yes⟩ := whole_run D f k world v tape (fun _ ↦ true)
    exact iff_of_true ⟨h.predicate,yes⟩ (by simp)
  · constructor
    · intro accepted _
      have reached := Broadcast.derived D f k C.early C.turns C.watch C.distinct world
        (v,tape) (fun _ ↦ true)
      exact ((reached.predicate k).mp accepted.1).2
    · intro small
      exact (Broadcast.scored D f k C.early C.turns C.watch C.distinct world (v,tape) pos
        (small rfl) 0 (by simp)).1

theorem side_iff (choose : (User m → P.PK) → Bool) (ω : Coins Ω (Bits n))
    (pos : 0 < k) (spare : places C < m+1) (room : budget C ≤ q) (d : Bool) :
    let t := trial D f k world C choose ω
    Game.Accept k true t ∧ Forced (places C) q k t d ↔
      choose (D.initial ω.1) = d ∧ (d = true → k ≤ C.turns) := by
  intro u
  have selected (yes : Game.Accept k true u) :
      Forced (places C) q k u (choose (D.initial ω.1)) :=
    chosen D f k world ω.1 ω.2 C choose (fun _ _ ↦ true) spare room pos yes
  constructor
  · rintro ⟨won,forced⟩
    obtain ⟨z,h⟩ := forced.1
    have eq := ((selected won).2 z h).symm.trans (forced.2 z h)
    exact ⟨eq,eq ▸ (acceptance D f k world C choose ω pos).mp won⟩
  · rintro ⟨rfl,good⟩
    have scored := (acceptance D f k world C choose ω pos).mpr good
    exact ⟨scored,selected scored⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)

theorem direction_mass (choose : P.PK → Bool) (meas : Measurable choose)
    (pos : 0 < k) (spare : places C < m+1) (room : budget C ≤ q)
    (g : Transform (Draw P m q h) n) (d : Bool) :
    let A := generate m q h hh K e
    (law (draws S m q h) (uniform n)).real {ω |
      let t := trial A g k world C (fun pk ↦ choose (pk C.first)) ω
      Game.Accept k true t ∧ Forced (places C) q k t d} =
      if d = true → k ≤ C.turns then S.pairs.real {p | choose p.1 = d} else 0 := by
  intro A
  simp only [side_iff A g k world C _ _ pos spare room d]
  by_cases ok : d = true → k ≤ C.turns
  · rw [ite_eq_left ok]
    simp only [and_iff_left ok]
    have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
      measurePreserving_fst
    have mp := (name_preserving S (m := m) (q := q) (h := h) (Wide.init C.first)).comp fst
    have check : MeasurableSet {p : Batch.Pair P | choose p.1 = d} :=
      (meas.comp measurable_fst) (measurableSet_singleton d)
    exact mp.measureReal_preimage check.nullMeasurableSet
  · simp [ok]

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
