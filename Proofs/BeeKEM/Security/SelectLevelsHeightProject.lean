module

public import Proofs.BeeKEM.Security.SelectLevelsHeightIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Light (P : Suite) (m q h : Nat) := P.PK × Extras P m q h

def reduceRow (tab : Table P m q (h+1)) (j : Slot q) (r : Row P m q (h+1)) : Light P m q h :=
  (r.1.1,fun l ↦ ((r.2 l.castSucc).1 ∘ ordinal m q h,(r.2 l.castSucc).2 ∘ route j tab))

def project (x : Draw P m q (h+1)) : Draw P m q h :=
  (x.1 ∘ embed, fun i ↦
    let r := reduceRow (table x) i (x.2 i)
    ((r.1,x.1 (focus i (Fin.last h))),r.2))

variable (hh : 0 < h) (x : Draw P m q (h+1)) (i : Slot q) {l : Nat}

theorem table_project : table (project x) = shortTable (table x) := rfl

theorem tags_project : Derived.tags (project x) = Derived.tags x := rfl

theorem key (le : l ≤ h) :
    (tape hh (project x) i).key l = (tape (Nat.succ_pos h) x i).key l := by
  simp only [tape,dite_eq_left (Nat.lt_succ_of_le le)]
  rcases le.eq_or_lt with rfl|lt
  · rw [dite_eq_right (lt_irrefl _)]
    rfl
  rw [dite_eq_left lt]
  rfl

theorem dummy (lt : l < h) :
    (tape hh (project x) i).dummy (l+1) = (tape (Nat.succ_pos h) x i).dummy (l+1) := by
  simp only [tape,dummyAt,Nat.add_sub_cancel,dite_eq_left lt,
    dite_eq_left (lt.trans (Nat.lt_succ_self h))]
  rfl

theorem coins (lt : l < h) {p : P.PK} (mem : p ∈ List.ofFn (prior i (table (project x)))) :
    (tape hh (project x) i).coins (l+1) p = (tape (Nat.succ_pos h) x i).coins (l+1) p := by
  simp only [tape,Nat.add_sub_cancel,dite_eq_left lt,dite_eq_left (lt.trans (Nat.lt_succ_self h))]
  change ((x.2 i).2 (Fin.castSucc ⟨l,lt⟩)).2 (route i (table x)
    (recipient i (shortTable (table x)) p)) = _
  rw [route_recipient i _ mem]
  rfl

theorem peers (u : User m) (t : Tree (User m) P) (lt : l < h) :
    layerPeers t u (tape hh (project x) i) l = layerPeers t u (tape (Nat.succ_pos h) x i) l := by
  rw [layerPeers,layerPeers,dummy hh x i lt]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height
