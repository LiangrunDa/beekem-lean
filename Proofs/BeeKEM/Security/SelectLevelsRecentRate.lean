module

public import Proofs.BeeKEM.Security.SelectLevelsRecentGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

open Replay.Nearby (origin pending)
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

def Irregular (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    ¬ Unseen i t ∧ ¬ Basic i t R

def Covered (R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t → ¬ (Profile.entire m q).OutsideWallet t.log k →
    Basic i t R ∧ ¬ Unseen i t

theorem covered_of_visible {t : Transcript (User m)} {R : Nat}
    (once : SingleEntry t) (order : Ordered i t) (size : (members i t).card ≤ R+1)
    (all : Visible t) : Covered k R i t :=
  fun _ _ ↦ ⟨⟨once,order,size⟩,all.not_unseen i⟩

theorem covered_of_additions {t : Transcript (User m)} {R : Nat}
    (once : SingleEntry t) (no : NoDeletion i t) (size : m ≤ R)
    (all : Visible t) : Covered k R i t :=
  covered_of_visible k i once no.ordered ((members_le ..).trans (Nat.succ_le_succ size)) all

variable (R : Nat) (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include limit room

theorem gap_error :
    ENNReal.ofReal |diff (prob (fun _ ↦ pending (origin m q h) k R i)) -
      diff (prob (fun _ ↦ Gap hh k R i))| ≤ ε + ε :=
  Replay.error_of_iff hh K e f k A S _ _ fun b v inj ↦
    (gap_iff hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj R).symm

theorem cold_error (pos : 0 < k) :
    ENNReal.ofReal |diff (prob (fun _ ↦ pending (origin m q h) k R i)) -
      diff (prob (fun _ ↦ Cold k i))| ≤ ε + ε + mass (prob (fun _ ↦ Irregular k R i)) := by
  refine Replay.signed hh K e f k A S _ _ _ fun b v inj ↦ ?_
  have same := gap_iff hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj R
  constructor
  · exact fun bad ↦ same.mpr (cold_gap hh K e f k i v.1 v.2 (fun _ ↦ b)
      (B v.1) (limit _) room inj R pos bad)
  intro lost
  have gap := same.mp lost
  refine or_iff_not_imp_left.mpr fun good ↦ ⟨gap.1,gap.2.1,fun cold ↦ good ⟨gap.1,cold⟩,?_⟩
  exact fun ok ↦ good (gap_cold hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1)
    (limit _) room inj R pos gap ok)

def Supports (p : Transcript (User m) → Prop) : Prop :=
  ∀ b (v : Coins (Draw P m q h) (Bits n)), p (Endpoint.run D f B k b v)

omit limit room in
theorem covered_zero (pos : 0 < k) (ok : Supports hh K e f k A (Covered k R i)) :
    mass (prob (fun _ ↦ Irregular k R i)) = 0 ∧ diff (prob (fun _ ↦ Cold k i)) = 0 := by
  have none (b : Bool) : prob (fun _ ↦ Irregular k R i) b = 0 := by
    have eq : Endpoint.actual D f B k (fun _ ↦ Irregular k R i) b = ∅ := by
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
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
