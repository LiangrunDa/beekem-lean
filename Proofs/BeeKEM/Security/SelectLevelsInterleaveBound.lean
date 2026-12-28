module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveRoot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links TracePlan
open Lineage (altitude)
open Replay.Mixed (Seed encode)

variable {a b c : Address m q h} {hh : 0 < h} {k l : Nat} {i j : Slot q}
    {t : Transcript (User m)} {C D : Set (Evidence m q h)} {E : Evidence m q h}
    {M : Profile m q} {p : Names.Region m}

variable {G : Net m q h}

def bound (h : Nat) (i : Slot q) (d : Nat) := min (i.val+2) (min h (d+1))

def Checks (C : Set (Evidence m q h)) (i : Slot q) (r : Nat) :=
  ∀ W : Finset (Evidence m q h), (↑W : Set (Evidence m q h)) ⊆ C →
    W.card ≤ r → Evidence.Joint (↑W : Set (Evidence m q h)) i

theorem shallow_iff (hh : 0 < h) (ok : Good C) {d : Nat} (low : Shallow C i d) :
    Evidence.Joint C i ↔ Checks C i (bound h i d) := by
  constructor
  · rintro ⟨M,deep,yes⟩ W sub _
    exact ⟨M,deep,fun E mem ↦ yes E (sub mem)⟩
  intro all
  rw [joint_iff hh ok,lower_root hh low]
  by_contra no
  obtain ⟨W,sub,card,bad⟩ := obstruction ok no
  have cap : W.card ≤ bound h i d := by
    change W.card ≤ min (i.val+1+1) (min d (h-1) + 1) at card
    unfold bound
    omega
  exact bad ((lower_root hh (C := W) (i := i) (d := d) (fun E mem ↦ low E (sub mem))).mp
    ((joint_iff hh (ok.sub sub)).mp (all W sub cap)))

theorem finite_iff (hh : 0 < h) (ok : Good C) :
    Evidence.Joint C i ↔ Checks C i (min (i.val+2) h) := by
  constructor
  · rintro ⟨M,deep,yes⟩ W sub _
    exact ⟨M,deep,fun E mem ↦ yes E (sub mem)⟩
  intro all
  rw [joint_iff hh ok]
  by_contra no
  obtain ⟨W,sub,card,bad⟩ := obstruction ok no
  change W.card ≤ min (i.val+1+1) (h-1+1) at card
  exact bad ((joint_iff hh (ok.sub sub)).mp (all W sub (by omega)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
