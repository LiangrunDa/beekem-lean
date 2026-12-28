module

public import Proofs.BeeKEM.Security.SelectLevelsTraceInterval

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links

open Replay.Ranked (origin pending)
open Replay.Mixed (Denied)

def Band (i : Slot q) (k : Nat) (t : Transcript (User m)) (a : WithTop Nat) : Prop :=
  Screen.Accept 1 i.val t ∧ a < (k : WithTop Nat) ∧ (k : WithTop Nat) ≤ upper t

def missing (hh : 0 < h) (R U k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Band i k t (threshold hh R U i t)

def expired (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Band i k t (ceiling hh i t)

theorem band_iff {t : Transcript (User m)} {i : Slot q} {k : Nat} {a : WithTop Nat}
    (log : Timing.EntryLog t.dag t.log) (pos : 0 < k) :
    Above i k t a ↔ Band i k t a := by
  constructor
  · rintro ⟨yes,lt⟩
    have le := accepted_le yes
    exact ⟨(accept_iff log yes Nat.one_pos).mpr
      ((WithTop.coe_le_coe.mpr pos).trans le),lt,le⟩
  rintro ⟨yes,lt,le⟩
  exact ⟨(accept_iff log yes pos).mpr le,lt⟩

theorem pending_band {t : Transcript (User m)} {i : Slot q} {k R U : Nat}
    (hh : 0 < h) (log : Timing.EntryLog t.dag t.log) (pos : 0 < k) :
    pending (origin m q h) k R U i t ↔ missing hh R U k i t :=
  (pending_iff hh).trans (band_iff log pos)

theorem expired_sub {i : Slot q} {k R U : Nat} {t : Transcript (User m)}
    {hh : 0 < h} (bad : expired hh k i t) : missing hh R U k i t :=
  ⟨bad.1,(threshold_le ..).trans_lt bad.2.1,bad.2.2⟩

section

open Wallet (necessary)
open Lineage (plan Review)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

local notation "M₀" => plan q hh V (i.val+1)
local notation "review" => Review V (i.val+1) (Transcript.log Y) k

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

theorem denied_band (pos : 0 < k) : Denied q h k i (tr) ↔ expired hh k i (tr) := by
  have log : Timing.EntryLog (tr).dag (tr).log := Timing.entries_derived D k (x,y) w B f
  refine Iff.trans ?_ (band_iff log pos)
  rw [denied_iff hh,Above]
  exact and_congr_right fun hit ↦ or_iff_right
    (not_not.mpr (feasible_of_update hh K e f k i x y w B limit room inj hit.2.2))

end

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

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)

theorem missing_eq (R U : Nat) (pos : 0 < k) :
    prob (fun _ ↦ pending (origin m q h) k R U i) = prob (fun _ ↦ missing hh R U k i) := by
  funext b
  unfold originalRate
  congr 1
  ext v
  exact pending_band hh (Timing.entries_derived D k v (fun _ ↦ b) (B v.1) f) pos

include limit room in
theorem expired_error (pos : 0 < k) :
    ENNReal.ofReal |diff (prob (fun _ ↦ expired hh k i)) -
      diff (prob (fun _ ↦ Denied q h k i))| ≤ ε + ε :=
  Replay.error_of_iff hh K e f k A S _ _ fun b v inj ↦
    denied_band hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj pos
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
