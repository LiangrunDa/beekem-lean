module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorGames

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

namespace Meter

open Live.Wave
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Syntax (BatchCase)

namespace Three

open MeasureTheory SingleChallenge Batch.Path

def cs (p rounds : Nat) (watch : Watch) : BatchCase 2 :=
  ⟨0, 1, [], by decide, p, rounds, watch⟩

def cap (p rounds : Nat) := 14 + 2*p + 2*rounds

theorem cap_eq (p rounds : Nat) (watch : Watch) : budget (cs p rounds watch) = cap p rounds := by
  simp only [budget,cs,BatchCase.capacity,Broadcast.capacity,
    List.length_nil,freshBudget,setupCost,cap]
  omega

def plan (p rounds : Nat) (watch : Watch) (V : Decisions P n 2) : Setup P n 2 :=
  ⟨cs p rounds watch,V⟩

theorem fits {p rounds fee : Nat} {watch : Watch} {V : Decisions P n 2}
    (cost : Within V (cap p rounds) fee) :
    (plan p rounds watch V).Fits (cap p rounds) 2 fee :=
  ⟨(cap_eq p rounds watch).le,le_rfl,cost⟩

variable {Ω : Type} (D : Data (User 2) Ω P n) (f : Transform Ω n)
    (k : Nat) (world : Nat → Bool) (p turns : Nat) (watch : Watch)

theorem reached (v : Ω) (tape : Nat → Bits n) (pos : 0 < k) (enough : k ≤ turns)
    (d : Bool) :
    let a := plan p turns watch (yes (P := P) (n := n) (fun _ ↦ ⟨d,1⟩))
    let t := Public.visible ((D.derived f).game.run
      (a.run.player (cap p turns+1)) k world (v,tape))
    Game.Accept k true t ∧ Forced 2 (cap p turns) k t d ∧
      (if d then Broadcast.Reached P 0 1 [] p turns watch t.dag t.log else Whole k t) := by
  intro a
  have ok : a.Fits (cap p turns) 2 (1+2) :=
    fits (yes_fast _ fun _ ↦ le_rfl)
  rw [ok.eq]
  exact two_sides D f k world v tape (cs p turns watch) (by change 2 < 2+1; decide)
    (cap_eq p turns watch).le pos enough d

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)

theorem mass {fee : Nat} (gate : P.PK → Tick Bool)
    (meas : Measurable (fun key ↦ (gate key).value)) (cost : ∀ key, (gate key).steps ≤ fee)
    (pos : 0 < k) (g : Transform (Draw P 2 (cap p turns) h) n) (d : Bool) :
    let a := plan p turns watch (yes (n := n) gate)
    let A := generate 2 (cap p turns) h hh K e
    (law (draws S 2 (cap p turns) h) (uniform n)).real {ω |
      let t := Public.visible ((A.derived g).game.run (a.run.player (cap p turns+1)) k world ω)
      Game.Accept k true t ∧ Forced 2 (cap p turns) k t d} =
      if d = true → k ≤ turns then S.pairs.real {v | (gate v.1).value = d} else 0 := by
  intro a A
  have ok : a.Fits (cap p turns) 2 (fee+2) := fits (yes_fast _ cost)
  rw [ok.eq]
  exact direction_mass k world (cs p turns watch) hh K e S
    (fun key ↦ (gate key).value) meas pos (by change 2 < 2+1; decide) (cap_eq p turns watch).le g d

end Three

end Meter

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
