module

public import Proofs.BeeKEM.Security.SelectLevelsSharedDirectory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

theorem issued (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (on : 0 < (required hh i t).keep j) : IsUpdate t.log (j.val+1) := by
  cases run with
  | mk K e f x y w B limit room inj =>
    have log := Roster.aligned_derived (generate m q h hh K e) k (x,y) w B f
    have alloc := allocated_derived hh K e f k x y w B limit room
    obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    rw [TracePlan.required_eq hh K e f k i x y w B limit room inj up] at on
    exact TracePlan.row_issued alloc log mem sent (d := j) (decide_eq_true on)

theorem earlier (right : Replay.RealLog q hh l r) (up : IsUpdate r.log (i.val+1))
    (low : (required hh i t).keep j < (required hh i r).keep j) : j < i := by
  have positive := Nat.zero_lt_of_lt low
  have old := Cone.le_event (Cone.required_mem right up positive)
  refine lt_of_le_of_ne (show j ≤ i from Nat.le_of_succ_le_succ old) ?_
  rintro rfl
  rw [required_deep,required_deep] at low
  exact (lt_irrefl _) low

theorem from_input {n : Nat} {xs : List (Finset (Address m q h))}
    (get : ((Evidence.byLog q h 0 t).inputs j)[n]? = some xs) :
    IsUpdate t.log (j.val+1) := by
  apply Evidence.issued_iff.mp
  by_contra off
  simp only [Evidence.byLog,Evidence.observe,Evidence.view,ite_eq_right off,
    List.getElem?_nil] at get
  contradiction

def CommonInputs (hh : 0 < h) (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → ∀ l r, p l r → ∀ j < i, IsUpdate t.log (j.val+1) →
    IsUpdate r.log (j.val+1) → 1 < (required hh i r).keep j →
    (required hh i t).keep j < (required hh i r).keep j →
    (Evidence.byLog q h 0 t).inputs j = (Evidence.byLog q h 0 r).inputs j

theorem CommonInputs.aligned (same : CommonInputs hh i p) (real : Real hh i p) : Aligned hh i p := by
  intro k t ht l r hr j n low high xs get g mem
  obtain ⟨right,hit⟩ := real l r hr
  have lt := low.trans_lt high
  have copy := same k t ht l r hr j (earlier right hit.2.2 lt) (from_input get)
    (issued right hit.2.2 (Nat.zero_lt_of_lt high)) ((Nat.le_add_left 1 n).trans_lt high) lt
  rw [copy] at get
  exact ⟨xs,get,mem⟩

theorem of_constant_high (eq : ∀ k t, p k t → ∀ l r, p l r → ∀ j < i,
    IsUpdate t.log (j.val+1) → IsUpdate r.log (j.val+1) →
    1 < (required hh i r).keep j → (required hh i t).keep j = (required hh i r).keep j) :
    CommonInputs hh i p :=
  fun k t ht l r hr j lt up rot high low ↦ (low.ne (eq k t ht l r hr j lt up rot high)).elim

theorem of_shape (real : Real hh i p) (same : Names.Uniform i p) : Aligned hh i p := by
  refine (of_constant_high ?_).aligned real
  intro k t ht l r hr j _ _ _ _
  obtain ⟨left,one⟩ := real k t ht
  obtain ⟨right,two⟩ := real l r hr
  exact congrFun (Names.keep_eq (same k t ht l r hr) left right one.2.2 two.2.2) j

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
