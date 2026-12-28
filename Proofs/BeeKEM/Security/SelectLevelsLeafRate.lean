module

public import Proofs.BeeKEM.Security.SelectLevelsLeafActual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

open TracePlan (Cold Supports Unseen no_later)
open Replay (mass)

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

def Irregular (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    ¬ Unseen i t ∧ ¬ Basic hh k R i t

variable (R : Nat) (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include limit room

theorem cold_error (pos : 0 < k) :
    ENNReal.ofReal |diff (prob (fun _ ↦ pending (references hh (choices m q)) k R i)) -
      diff (prob (fun _ ↦ Cold k i))| ≤ ε + ε + mass (prob (fun _ ↦ Irregular hh k R i)) := by
  refine Replay.signed hh K e f k A S _ _ _ fun b v inj ↦ ?_
  have same := pending_iff (k := k) (R := R) (i := i) (t := Endpoint.run D f B k b v) hh
  constructor
  · exact fun bad ↦ same.mpr (cold_missed hh K e f k i v.1 v.2 (fun _ ↦ b)
      (B v.1) (limit _) room inj R pos bad)
  intro lost
  have gap := same.mp lost
  refine or_iff_not_imp_left.mpr fun good ↦ ⟨gap.1,gap.2.1,fun cold ↦ good ⟨gap.1,cold⟩,?_⟩
  exact fun ok ↦ good (missed_cold hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1)
    (limit _) room inj R pos gap ok)

omit limit room in
theorem covered_zero {l : Nat} {hl : 0 < l} (pos : 0 < k) (ok : Supports hh K e f k A (Covered hl k R i)) :
    mass (prob (fun _ ↦ Irregular hl k R i)) = 0 ∧ diff (prob (fun _ ↦ Cold k i)) = 0 := by
  have none (b : Bool) : prob (fun _ ↦ Irregular hl k R i) b = 0 := by
    have eq : Endpoint.actual D f B k (fun _ ↦ Irregular hl k R i) b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v bad
      exact bad.2.2.2 (ok b v bad.1 bad.2.1).1
    rw [originalRate,eq,measureReal_empty]
  refine ⟨Replay.mass_zero none,?_⟩
  have zero (b : Bool) : prob (fun _ ↦ Cold k i) b = 0 := by
    have eq : Endpoint.actual D f B k (fun _ ↦ Cold k i) b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v bad
      obtain ⟨x,s,leak,_,no⟩ := bad.2
      have blocked : ¬ (Profile.entire m q).OutsideWallet
          (Endpoint.run D f B k b v).log k := by
        intro free
        have le := (free x s leak).1 rfl
        exact pos.not_ge (le.trans (no_later (t := Endpoint.run D f B k b v) no _ _).le)
      exact (ok b v bad.1 blocked).2 bad.2
    rw [originalRate,eq,measureReal_empty]
  simp [diff,zero]
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
