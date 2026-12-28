module

public import Proofs.BeeKEMVariants.D1.Paths.ResetTree

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {A B C K : Type} {M Q i j : ℕ} {q : Fin Q} {xs : List ℕ} {read : Reader M K}
  {g : Variants.C1.History (Fin M)} {s : View} {key : ℕ → K}
  {w : Version Q M} {z : Result Q M K}

structure Answer (C : Type) where
  value : Option C
  visits : ℕ

def query [DecidableEq B] (atRow : A → B) (field : A → C) (x : B) : List A → Answer C
  | [] => ⟨none,0⟩
  | a::as =>
    if atRow a = x then ⟨some (field a),1⟩ else
      let y := query atRow field x as
      ⟨y.value,y.visits+1⟩

theorem query_le [DecidableEq B] (atRow : A → B) (field : A → C) (x : B) (ys : List A) :
    (query atRow field x ys).visits ≤ ys.length := by
  induction ys with
  | nil => exact le_rfl
  | cons a as ih =>
    rw [query,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.succ_le_succ ih

theorem query_iff [DecidableEq B] (atRow : A → B) (field : A → C) (x : B) (v : C)
    {ys : List A} (nd : (ys.map atRow).Nodup) :
    (query atRow field x ys).value = some v ↔ ∃ r ∈ ys, atRow r = x ∧ field r = v := by
  induction ys with
  | nil => simp [query]
  | cons a as ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [query]
    split
    · rename_i e
      constructor
      · intro h
        exact ⟨a,List.mem_cons_self,e,Option.some.inj h⟩
      rintro ⟨r,m,f,h⟩
      rcases List.mem_cons.mp m with h' | m'
      · subst r
        exact congrArg some h
      exact False.elim (nd.1 (List.mem_map.mpr ⟨r,m',f.trans e.symm⟩))
    rename_i e
    rw [show (Answer.mk _ _).value = _ from rfl,ih nd.2]
    constructor
    · rintro ⟨r,m,f,h⟩
      exact ⟨r,List.mem_cons_of_mem _ m,f,h⟩
    rintro ⟨r,m,f,h⟩
    rcases List.mem_cons.mp m with h' | m'
    · exact False.elim (e (h' ▸ f))
    exact ⟨r,m',f,h⟩

def Available (g : Variants.C1.History (Fin M)) (s : View) (key : ℕ → K)
    (read : Reader M K) : Prop :=
  ∀ j ∈ roster g s, read j = ((g.event j).author,key j)

def Result.pos (z : Result Q M K) (j : ℕ) := (query Row.born Row.slot j z.rows).value
def Result.addr (z : Result Q M K) (x : Fin M) := (query Row.owner Row.born x z.rows).value
def Result.seat (z : Result Q M K) (x : Fin M) := query Row.owner Row.slot x z.rows

namespace Rebuilt

theorem count (ok : Rebuilt q read xs w z) : z.rows.length = w.n := by
  rw [← ok.length,← ok.rows,List.length_map]

theorem member (ok : Rebuilt q read xs w z) (hi : i ∈ leaves w.n)
    (atv : w.nodes i = .leaf (tag Q M j)) : row read i j ∈ z.rows :=
  (ok.exactRow _).mpr ⟨hi,atv,rfl,rfl⟩

theorem distinct (ok : Rebuilt q read xs w z) (nd : xs.Nodup) :
    (z.rows.map Row.born).Nodup := ok.rows.symm ▸ nd

theorem index (ok : Rebuilt q read xs w z) (nd : xs.Nodup) :
    D1Recovery.Index (tag Q M) w.n w.nodes z.pos := by
  intro j i
  rw [Result.pos,query_iff _ _ _ _ (ok.distinct nd)]
  constructor
  · rintro ⟨r,h,rfl,rfl⟩
    obtain ⟨hi,he,_⟩ := (ok.exactRow r).mp h
    exact ⟨hi,he⟩
  rintro ⟨hi,he⟩
  exact ⟨_,ok.member hi he,rfl,rfl⟩

theorem public_row (ok : Rebuilt q read xs w z) (fit : w.ok (roster g s))
    (seen : Available g s key read) {r : Row M K} (h : r ∈ z.rows) :
    address g s r.owner = some r.born ∧ r.key = key r.born := by
  obtain ⟨hi,he,own,pk⟩ := (ok.exactRow _).mp h
  have m := fit.mem_of_leaf hi he
  rw [seen _ m] at own pk
  rw [own]
  exact ⟨(Finset.mem_filter.mp m).2,pk⟩

theorem owners (ok : Rebuilt q read xs w z) (fit : w.ok (roster g s))
    (seen : Available g s key read) (nd : xs.Nodup) :
    (z.rows.map Row.owner).Nodup := by
  let who := fun j ↦ (read j).1
  have e : z.rows.map Row.owner = (z.rows.map Row.born).map who := by
    rw [List.map_map]
    exact List.map_congr_left fun r m ↦ ((ok.exactRow r).mp m).2.2.1
  rw [e]
  apply List.Nodup.map_on _ (ok.distinct nd)
  intro i a j b eq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp a
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp b
  have same : r.owner = t.owner :=
    ((ok.exactRow r).mp hr).2.2.1.trans (eq.trans ((ok.exactRow t).mp ht).2.2.1.symm)
  have hit := (ok.public_row fit seen hr).1
  rw [same] at hit
  exact Option.some.inj (hit.symm.trans (ok.public_row fit seen ht).1)

theorem identity (ok : Rebuilt q read xs w z) (fit : w.ok (roster g s))
    (seen : Available g s key read) (nd : xs.Nodup) (x : Fin M) :
    z.addr x = address g s x := by
  apply Option.ext
  intro j
  rw [Result.addr,query_iff _ _ _ _ (ok.owners fit seen nd)]
  constructor
  · rintro ⟨r,h,rfl,rfl⟩
    exact (ok.public_row fit seen h).1
  intro hit
  obtain ⟨i,hi,he⟩ := fit.locate (mem_roster.mpr ⟨x,hit⟩)
  have h := ok.member hi he
  exact ⟨_,h,address_unique (ok.public_row fit seen h).1 hit,rfl⟩

theorem station (ok : Rebuilt q read xs w z) (fit : w.ok (roster g s))
    (seen : Available g s key read) (nd : xs.Nodup) (x : Fin M) :
    (z.seat x).value = loc g s w x ∧ (z.seat x).visits ≤ w.n := by
  refine ⟨?_,(query_le _ _ _ _).trans_eq ok.count⟩
  apply Option.ext
  intro i
  rw [Result.seat,query_iff _ _ _ _ (ok.owners fit seen nd),loc_spec fit]
  constructor
  · rintro ⟨r,h,rfl,rfl⟩
    obtain ⟨hi,he,_⟩ := (ok.exactRow _).mp h
    exact ⟨hi,_,(ok.public_row fit seen h).1,he⟩
  rintro ⟨hi,j,hit,he⟩
  have h := ok.member hi he
  exact ⟨_,h,address_unique (ok.public_row fit seen h).1 hit,rfl⟩

end Rebuilt
end BeeKEMVariants.Dynamic.D1Reset
