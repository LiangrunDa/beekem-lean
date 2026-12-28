module

public import Proofs.BeeKEM.Security.SelectLevelsNamesJoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan
open Replay.Mixed (Seed encode)

variable {p : Region m} {α : Type}

def Conflict (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) (l : Nat)
    (r : Transcript (User m)) : Prop :=
  ∃ u, (required hh i t).initial u = true ∧ ¬ permits q l r u

def Coloring (hh : 0 < h) (i : Slot q) (p : Region m) (α : Type) :=
  ∃ c : ∀ k t, p k t → α, ∀ k t ht l r hr,
    Conflict hh i t l r → c k t ht ≠ c l r hr

def Directory (h : Nat) (i : Slot q) (p : Region m) (α : Type) :=
  ∃ d : α → Seed m q h, ∀ k t, p k t → ∃ j, (Evidence.byLog q h k t).Valid (encode i (d j))

theorem excludes {x : Seed m q h} (ok : (Evidence.byLog q h k t).Valid (encode i x))
    (ok' : (Evidence.byLog q h k' r).Valid (encode i x)) : ¬ Conflict hh i t k' r := by
  rintro ⟨u,on,bad⟩
  exact bad (ok'.1 u ((forced ok (Replay.Mixed.deep i x).ge).1 u on))

theorem Directory.coloring (ok : Directory h i p α) (hh : 0 < h) : Coloring hh i p α := by
  obtain ⟨d,yes⟩ := ok
  choose c serves using yes
  refine ⟨c,fun k t ht l r hr bad eq ↦ ?_⟩
  have first := serves k t ht
  rw [eq] at first
  exact excludes first (serves l r hr) bad

theorem directory_iff (real : Real hh i p) (same : Uniform i p) :
    Directory h i p α ↔ Reviewed hh i p ∧ Coloring hh i p α := by
  constructor
  · intro ok
    refine ⟨?_,ok.coloring hh⟩
    obtain ⟨d,use⟩ := ok
    intro k t ht
    obtain ⟨j,safe⟩ := use k t ht
    obtain ⟨run,hit⟩ := real k t ht
    exact (run.checked hit).mp (full_of_valid safe (Replay.Mixed.deep i (d j)).ge)
  rintro ⟨old,c,proper⟩
  let fiber (j : α) : Region m := fun k t ↦ ∃ ht : p k t, c k t ht = j
  have joint (j : α) : Joint h i (fiber j) := by
    have sub : ∀ k t, fiber j k t → p k t := fun _ _ mem ↦ mem.choose
    apply (joint_iff (fun k t mem ↦ real k t (sub k t mem))
      (fun k t ht l r hr ↦ same k t (sub k t ht) l r (sub l r hr))).mpr
    refine ⟨fun k t ht ↦ old k t (sub k t ht),?_⟩
    rintro k t ⟨ht,e⟩ l r ⟨hr,e'⟩ u on
    by_contra bad
    exact proper k t ht l r hr ⟨u,on,bad⟩ (e.trans e'.symm)
  unfold Joint at joint
  choose d use using joint
  exact ⟨d,fun k t ht ↦ ⟨_,use (c k t ht) k t ⟨ht,rfl⟩⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
