module

public import Proofs.BeeKEM.Security.SelectLevelsNamesColor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan
open Participation (authors mem_authors)
open LeafChoice (blocked mem_blocked)

variable {u : User m}

def untouched (i : Slot q) (t : Transcript (User m)) : Finset (User m) :=
  members i t \ authors i t

theorem member_of_init (on : Sum.inl u ∈ roster i t) : u ∈ members i t := by
  obtain ⟨b,live,same⟩ := mem_image.mp on
  unfold TracePlan.address at same
  cases e : Roster.entry t.log ((stamped i t b).getD 0) <;> simp only [e,TracePlan.coordinate,
    Sum.inl.injEq,reduceCtorEq] at same
  exact same ▸ live

theorem init_of_member (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (live : u ∈ members i t) (none : u ∉ authors i t) : Sum.inl u ∈ roster i t := by
  obtain ⟨_,v,log,mem⟩ := Cone.aligned run up
  obtain ⟨_,leaf⟩ := (member_iff log mem).mp live
  obtain ⟨j,issued,_,stamp⟩ := (stamped_tied log mem).label leaf
  have sub := v.net.dag.event_subset v.closed mem
  refine mem_image.mpr ⟨u,live,?_⟩
  rw [TracePlan.address,stamp,Option.getD_some,log.entry_eq issued sub]
  cases eq : Archive.entry v.net j with
  | none => rfl
  | some a =>
    have used := Origin.used_of_issued (issued_subset _ _ sub issued)
    rw [eq] at used
    rw [Archive.entry_some eq] at issued
    have past := (issued_succ_iff.mp issued).1
    rw [log.graph] at past
    exact (none (mem_authors.mpr ⟨a,past,(log.rotate_iff used.1).mpr used.2⟩)).elim

theorem initial_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (reg : Regular i t) : (required hh i t).initial u = true ↔ u ∈ untouched i t := by
  have eq : (required hh i t).initial u = true ↔ Sum.inl u ∈ roster i t := by
    rw [← run.current hit reg,mem_chosen]
    rfl
  rw [untouched,mem_sdiff]
  refine ⟨fun on ↦ ⟨member_of_init (eq.mp on),?_⟩,
    fun both ↦ eq.mpr (init_of_member run hit.2.2 both.1 both.2)⟩
  exact Participation.initial_iff.mp ((stale_empty hit.2.2).mp (run.no_stale hit reg)
    (.inl u) on)

theorem permits_iff : permits q k t u ↔ u ∉ blocked k t := by
  rw [mem_blocked (h := 0) (q := q),Bool.not_eq_false]
  rfl

theorem conflict_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (reg : Regular i t) :
    Conflict hh i t k' r ↔ ¬ Disjoint (untouched i t) (blocked k' r) := by
  simp only [Conflict,initial_iff run hit reg,permits_iff,not_not,not_disjoint_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
