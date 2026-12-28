module

public import Proofs.BeeKEM.Security.SelectLevelsNamesRegular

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

theorem unseen_blocked (pos : 0 < k) {s : View} (leak : Query.compromise u s ∈ t.log)
    (none : ¬ ∃ o ∈ s, IsUpdate t.log o) : u ∈ blocked k t := by
  by_contra safe
  have le := Common.Pack.Labeling.permitted_initial.mp ((permits_iff (q := 0)).mpr safe) s leak
  rw [no_later none] at le
  exact pos.not_ge le

theorem checked_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (reg : Regular i t) :
    CheckedOld hh k i t ↔ Disjoint (untouched i t) (blocked k t) := by
  constructor
  · intro checked
    have ok := (Cone.valid_seed_iff run hit).mpr checked
    rw [Cone.encode_seed run hit.2.2] at ok
    exact disjoint_left.mpr fun u on ↦ (permits_iff (q := q)).mp
      (ok.1 u ((initial_iff run hit reg).mpr on))
  intro safe
  apply (run.checked hit).mp
  by_cases pos : 0 < k
  · apply (run.full hit reg pos).mpr
    rintro ⟨b,s,leak,on,none⟩
    have live := (initial_iff run hit reg).mp
      (mem_chosen.mp ((run.current hit reg).symm.subset on))
    exact disjoint_left.mp safe live (unseen_blocked pos leak none)
  have zero := Nat.eq_zero_of_not_pos pos
  subst k
  exact run.ready hit

variable {p : Region m} {α : Type}

def Separated (i : Slot q) (p : Region m) (α : Type) :=
  ∃ c : ∀ k t, p k t → α, ∀ k t ht l r hr, c k t ht = c l r hr →
    Disjoint (untouched i t) (blocked l r)

theorem regular_iff (real : Real hh i p) (same : Uniform i p)
    (reg : ∀ k t, p k t → Regular i t) :
    Directory h i p α ↔ Separated i p α := by
  rw [directory_iff real same]
  have test (k t) (ht : p k t) (l r) : Conflict hh i t l r ↔
      ¬ Disjoint (untouched i t) (blocked l r) :=
    conflict_iff (real k t ht).1 (real k t ht).2 (reg k t ht)
  constructor
  · rintro ⟨_,c,proper⟩
    exact ⟨c,fun k t ht l r hr e ↦ by_contra fun bad ↦
      proper k t ht l r hr ((test k t ht l r).mpr bad) e⟩
  rintro ⟨c,free⟩
  refine ⟨fun k t ht ↦ ?_,c,fun k t ht l r hr conflict e ↦
    (test k t ht l r).mp conflict (free k t ht l r hr e)⟩
  exact (checked_iff (real k t ht).1 (real k t ht).2 (reg k t ht)).mpr
    (free k t ht k t ht rfl)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
