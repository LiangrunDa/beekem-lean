module

public import Proofs.BeeKEMVariants.D1.Wire.EngineLocal

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

variable {Q : ℕ}

abbrev Job (Q : ℕ) := ℕ × Ref Q × Ref Q

structure Input (Q : ℕ) where
  here : Fin Q
  root : Ref Q
  jobs : List (Job Q)

structure Route where
  ids : List ℕ
  g : Guide
  reads : ℕ
  ticks : ℕ

def debit (now : Fin Q) (r : Ref Q) : ℕ := if r.1 = now then 0 else 1

def touches (now : Fin Q) (j : Job Q) := debit now j.2.1 + debit now j.2.2

def sides (bank : Bank Q) (now : Fin Q) (j : Job Q) : Aside :=
  (pick bank now j.2.1,pick bank now j.2.2)

def fold (bank : Bank Q) (now : Fin Q) : List (Job Q) → Route → Route
  | [],acc => acc
  | j::js,acc =>
    let h := sides bank now j
    fold bank now js ⟨j.1::acc.ids,⟨acc.g.root,h::acc.g.rows⟩,
      acc.reads+touches now j,acc.ticks+32⟩

def route (bank : Bank Q) (live : Bool) (p : Input Q) : Route :=
  let r := if live then pick bank p.here p.root else none
  let n := if live then debit p.here p.root else 0
  fold bank p.here p.jobs ⟨[],⟨r,[]⟩,n,16⟩

theorem debit_le (now : Fin Q) (r : Ref Q) : debit now r ≤ 1 := by
  unfold debit
  split <;> decide

theorem fold_spec (bank : Bank Q) (now : Fin Q) (js : List (Job Q)) (acc : Route) :
    let a := fold bank now js acc
    a.ids = (js.map Prod.fst).reverse ++ acc.ids ∧
    a.g.rows = (js.map (sides bank now)).reverse ++ acc.g.rows ∧ a.g.root = acc.g.root ∧
    a.reads ≤ 2*js.length + acc.reads ∧ a.ticks = 32*js.length + acc.ticks := by
  induction js generalizing acc with
  | nil => simp [fold]
  | cons j js ih =>
    rw [fold]
    obtain ⟨first,second,root,count,fee⟩ := ih
      ⟨j.1::acc.ids,⟨acc.g.root,sides bank now j::acc.g.rows⟩,
        acc.reads+touches now j,acc.ticks+32⟩
    have h := debit_le now j.2.1
    have k := debit_le now j.2.2
    dsimp only [touches] at count fee
    simp only [touches,List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,
      List.nil_append,List.length_cons]
    exact ⟨first,second,root,by omega,by omega⟩

theorem route_spec (bank : Bank Q) (live : Bool) (p : Input Q) :
    let a := route bank live p
    a.ids = (p.jobs.map Prod.fst).reverse ∧
    a.g.rows = (p.jobs.map (sides bank p.here)).reverse ∧
    (live → a.g.root = pick bank p.here p.root) ∧
    a.reads ≤ 2*p.jobs.length + live.toNat ∧ a.ticks = 32*p.jobs.length+16 := by
  obtain ⟨l,r,s,h,c⟩ := fold_spec bank p.here p.jobs
    ⟨[],⟨if live then pick bank p.here p.root else none,[]⟩,
      if live then debit p.here p.root else 0,16⟩
  rw [List.append_nil] at l r
  refine ⟨l,r,?_,?_,c⟩
  · intro yes
    exact s.trans (ite_eq_left yes)
  apply h.trans
  exact Nat.add_le_add_left (by cases live <;> first | exact le_rfl | exact debit_le ..) _

theorem sort_rev (d : Finset ℕ) : (d.sort (· ≥ ·)).reverse = d.sort (· ≤ ·) := by
  have ord : (d.sort (· ≥ ·)).reverse.Pairwise (· < ·) :=
    List.pairwise_reverse.mpr d.sortedGT_sort.pairwise
  have eq := ord.sortedLT.sort_toFinset
  rw [List.toFinset_reverse,Finset.sort_toFinset] at eq
  exact eq.symm

structure Aligned (bank : Bank Q) (live : Bool) (p : Input Q) (d : Finset ℕ)
    (base : ℕ → Hint) : Prop where
  order : p.jobs.map Prod.fst = d.sort (· ≥ ·)
  hits : ∀ j ∈ p.jobs, sides bank p.here j = arms base j.1
  root : live → pick bank p.here p.root = base 1

variable {p : Input Q} {d : Finset ℕ} {bank : Bank Q} {live : Bool} {base : ℕ → Hint}

theorem Aligned.size (ok : Aligned bank live p d base) : p.jobs.length = d.card := by
  rw [← List.length_map (f := Prod.fst),ok.order,Finset.length_sort]

theorem Aligned.ids (ok : Aligned bank live p d base) :
    (route bank live p).ids = d.sort (· ≤ ·) := by
  rw [(route_spec ..).1,ok.order,sort_rev]

theorem Aligned.run (ok : Aligned bank live p d base) (C : Local) (z M : ℕ)
    (batch : D1Tape.Batch) :
    Engine.run C z M live (route bank live p).g batch =
      Engine.run C z M live (guide d base) batch := by
  obtain ⟨_,eq,root,_⟩ := route_spec bank live p
  have h : p.jobs.map (sides bank p.here) = (p.jobs.map Prod.fst).map (arms base) := by
    rw [List.map_map]
    exact List.map_congr_left ok.hits
  rw [h,ok.order,← List.map_reverse,sort_rev] at eq
  by_cases hit : live
  · have r := (root hit).trans (ok.root hit)
    simp only [Engine.run,ite_eq_left hit,guide,r,eq]
  simp only [Engine.run,ite_eq_right hit,guide,eq]

end BeeKEMVariants.Dynamic.D1Wire.Engine
