module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofPointer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

variable {p : Fin (h+1)}

theorem init_place (run : Replay.RealLog q hh k t) {y : User m}
    (bad : clash (base t (init (q := q) (h := h) y)) t k x s u) :
    x = y ∧ u = none := by
  have all := (Strata.flat_graded m q (Fin.last h)).valid run
  have ok : (Evidence.byLog q h 0 t).Valid (Grow.solo q y) :=
    (Grow.solo_iff y).mpr (all.1 y rfl)
  have why := clash_of_mark bad ok (decide_eq_true rfl)
  cases u with
  | none => exact ⟨(of_decide_eq_true why.1).symm,rfl⟩
  | some i => exact (Bool.noConfusion (show false = true from why.1.1))

def firstRow (m : Nat) (j : Slot q) : Profile m q :=
  ⟨fun _ ↦ false,fun i ↦ if i = j then 1 else 0⟩

theorem first_valid (run : Replay.RealLog q hh k t) (j : Slot q) :
    (Evidence.byLog q h 0 t).Valid (firstRow m j) := by
  have all := (Strata.flat_graded m q (Fin.last h)).valid run
  refine ⟨fun _ on ↦ (Bool.noConfusion on),fun i ↦ ⟨fun _ ↦ (all.2 i).1 hh,?_⟩⟩
  intro l _ _ lt
  have cap : (firstRow m j).keep i ≤ 1 := by simp only [firstRow]; split <;> decide
  omega

theorem first_place (run : Replay.RealLog q hh k t) (one : p.val = 1)
    (bad : clash (base t (pointer p (.inr j))) t k x s u) : u = some j := by
  have pos : 0 < p.val := by omega
  have on : (firstRow m j).mark (pointer p (.inr j)) = true :=
    (pointer_iff pos _ _).mpr (by simp [Bands.threshold,level,firstRow,one])
  have why := clash_of_mark bad (first_valid run j) on
  cases u with
  | none => exact (Bool.noConfusion (show false = true from why.1))
  | some i =>
    have yes : 0 < (firstRow m j).keep i := of_decide_eq_true why.1.1
    by_cases eq : i = j
    · exact congrArg some eq
    simp [firstRow,eq] at yes

def Place (h k : Nat) (t : Transcript (User m)) (d : Nat) (x : User m)
    (u : Option (Slot q)) : Coord m q → Prop
  | .inl y => x = y ∧ u = none
  | .inr j => (d = 1 → u = some j) ∧ ∀ i, u = some i →
      i ≤ j ∧ (0 < (Evidence.byLog q h k t).optimal.keep j → i < j)

theorem place (run : Replay.RealLog q hh k t) (pos : 0 < p.val)
    (leak : Query.compromise x s ∈ t.log) (bad : clash (base t (pointer p c)) t k x s u) :
    Place h k t p.val x u c := by
  cases c with
  | inl => exact init_place run bad
  | inr j =>
    refine ⟨fun one ↦ first_place run one bad,?_⟩
    rintro i rfl
    rw [pointer,dite_eq_left pos] at bad
    have le := row_le run bad
    refine ⟨le,fun high ↦ lt_of_le_of_ne le ?_⟩
    intro eq
    have off : (Evidence.byLog q h k t).optimal.keep i = 0 :=
      WalletGap.excluded leak bad (Evidence.optimal_valid (Evidence.byLog q h k t))
    exact high.ne' (eq ▸ off)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
