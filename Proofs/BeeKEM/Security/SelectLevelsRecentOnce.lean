module

public import Proofs.BeeKEM.Security.SelectLevelsRecentWallet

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

def SingleEntry (t : Transcript (User m)) := ∀ b, Timing.Once t.log b

variable (log : Roster.Aligned v t.dag t.log)

theorem initial_creator (seen : 0 ∈ v.net.issued v.seen b) : b = v.net.creator := by
  by_contra ne
  simp [Network.issued,Network.personal,ne] at seen

include log

theorem initial_add (seen : j+1 ∈ v.net.issued v.seen b)
    (eq : Archive.entry v.net (j+1) = none) :
    0 < j ∧ ∃ a, Query.add a b j ∈ t.log := by
  obtain ⟨mem,add|rot⟩ := issued_succ_iff.mp seen
  · exact ⟨log.positive j mem,(log.add_iff mem).mpr add⟩
  cases msg : v.net.msg j <;>
    simp [msg,Message.Rotates,Archive.entry,Network.isUpdate] at rot eq

theorem enrolled (actual : Timing.EntryLog t.dag t.log) (once : Timing.Once t.log b)
    {s : View} (sub : s ⊆ v.seen) : Archive.EnrolledFirst v.net s b := by
  intro a d ha hd join up
  obtain ⟨author,add⟩ := (log.add_iff (sub ha)).mpr join
  exact once.joined_first actual author a d (log.positive _ (sub ha)) (log.positive _ (sub hd))
    add ((log.rotate_iff (sub hd)).mpr up)

variable (created : Query.create v.net.creator 0 ∈ t.log) (once : SingleEntry t)
include created once

theorem initial_unique (one : j ∈ v.net.issued v.seen b) (two : l ∈ v.net.issued v.seen b)
    (first : Archive.entry v.net j = none) (second : Archive.entry v.net l = none) : j = l := by
  have only := once b
  cases j <;> cases l
  · rfl
  · obtain ⟨pos,a,add⟩ := initial_add log two second
    exact (only.1 ((initial_creator one).symm ▸ created) a _ pos add).elim
  · obtain ⟨pos,a,add⟩ := initial_add log one first
    exact (only.1 ((initial_creator two).symm ▸ created) a _ pos add).elim
  obtain ⟨pj,a,add⟩ := initial_add log one first
  obtain ⟨pl,d,join⟩ := initial_add log two second
  exact congrArg Nat.succ (only.2 a d _ _ pj pl add join)

theorem entry_unique (one : j ∈ v.net.issued v.seen b) (two : l ∈ v.net.issued v.seen b)
    (same : Archive.entry v.net j = Archive.entry v.net l) : j = l := by
  cases first : Archive.entry v.net j with
  | none => exact initial_unique log created once one two first (same.symm.trans first)
  | some _ =>
    exact (Archive.entry_some first).trans (Archive.entry_some (same.symm.trans first)).symm

theorem person_unique (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    {d : User m} (one : IssuedAt v.net v.ops v.seen p (.person b j))
    (two : IssuedAt v.net v.ops v.seen p (.person d l)) : b = d ∧ j = l := by
  have same := Option.some.inj (Lineage.same_place alloc inj one two)
  obtain ⟨rfl,eq⟩ := alloc.bound.injective hh (used_of_issued one.1) (used_of_issued two.1) same
  exact ⟨rfl,entry_unique log created once one.1 two.1 eq⟩
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
