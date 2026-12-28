module

public import Proofs.BeeKEM.Security.SelectLevelsRecentOnce

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {x : Draw P m q h} {hh : 0 < h} {b u : User m} {τ : Tape P}
    {c j l : Nat} {i : Slot q} {p : P.PK}

variable {s : Security.Slot (User m)} (alloc : Allocated hh x v)
    (inj : Function.Injective (table x))
include alloc inj

theorem layer_unique (one : IssuedAt v.net v.ops v.seen p (.layer c j))
    (two : IssuedAt v.net v.ops v.seen p s) : Security.Slot.layer c j = s := by
  obtain ⟨u,τ,up,lt,_⟩ := one.2.issuer v.honest one.1
  have high := Lineage.same_height alloc inj ⟨_,one,rfl⟩ two
  cases s with
  | person => simp only [Security.Slot.height] at high; omega
  | spare => simp only [Security.Slot.height] at high; omega
  | layer d l =>
    obtain ⟨u',τ',up',lt',_⟩ := two.2.issuer v.honest two.1
    have eq := Lineage.same_place alloc inj one two
    have cap := (Nat.sub_le _ j).trans_lt (alloc.row c one.1 u τ up).1
    have cap' := (Nat.sub_le _ l).trans_lt (alloc.row d two.1 u' τ' up').1
    simp only [place,dite_eq_left cap,dite_eq_left cap'] at eq
    have same := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj eq)))).1
    obtain rfl := alloc.bound.same one.1 two.1 same
    simp only [Security.Slot.height] at high
    rw [show j = l by omega]

theorem spare_unique (one : IssuedAt v.net v.ops v.seen p (.spare c j))
    (two : IssuedAt v.net v.ops v.seen p s) : Security.Slot.spare c j = s := by
  have eq := Lineage.same_place alloc inj one two
  obtain ⟨inside,u,τ,up,pos,le,key⟩ := one
  have cap := ((Nat.sub_le j 1).trans le).trans_lt (alloc.row c inside u τ up).1
  cases s with
  | layer => exact (layer_unique (s := .spare c j) alloc inj two ⟨inside,u,τ,up,pos,le,key⟩).symm
  | person b idx =>
    cases he : Archive.entry v.net idx <;>
      simp [place,dite_eq_left cap,he,personal,spare,init,focus] at eq
  | spare d l =>
    obtain ⟨inside',u',τ',up',pos',le',_⟩ := two
    have cap' := ((Nat.sub_le l 1).trans le').trans_lt (alloc.row d inside' u' τ' up').1
    simp only [place,dite_eq_left cap,dite_eq_left cap'] at eq
    obtain ⟨same,col⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Option.some.inj eq)))
    have num : j-1 = l-1 := congrArg Fin.val col
    rw [alloc.bound.same inside inside' same,show j = l by omega]

theorem fresh (log : Roster.Aligned v t.dag t.log) (created : Query.create v.net.creator 0 ∈ t.log)
    (once : SingleEntry t) : Security.Fresh v.net v.ops v.seen := by
  rintro p (⟨b,n⟩|⟨c,j⟩|⟨c,j⟩) s left right
  · cases s with
    | person =>
      obtain ⟨rfl,rfl⟩ := person_unique log created once alloc inj left right
      rfl
    | layer => exact (layer_unique alloc inj right left).symm
    | spare => exact (spare_unique alloc inj right left).symm
  · exact layer_unique alloc inj left right
  exact spare_unique alloc inj left right
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
