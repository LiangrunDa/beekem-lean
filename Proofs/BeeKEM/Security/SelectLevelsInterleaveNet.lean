module

public import Proofs.BeeKEM.Security.SelectLevelsInterleaveStop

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

structure Net (m q h : Nat) where
  link : Address m q h → Address m q h → Prop
  halt : Address m q h → Prop

variable {G : Net m q h}

abbrev Net.Reach (G : Net m q h) := Relation.ReflTransGen G.link

def Net.Open (G : Net m q h) (a : Address m q h) := ∀ b, G.Reach a b → ¬G.halt b

noncomputable def Net.points (G : Net m q h) (a : Address m q h) : Finset (Address m q h) := by
  classical
  exact univ.filter (G.Reach a)

theorem Net.mem : b ∈ G.points a ↔ G.Reach a b := by
  classical
  simp only [points,mem_filter,mem_univ,true_and]

noncomputable def Net.table (G : Net m q h) (a : Address m q h) := TracePlan.pack (G.points a)

theorem Net.on (path : G.Reach a b) : (G.table a).mark b = true :=
  TracePlan.marked (Net.mem.mpr path)

theorem Net.deep (G : Net m q h) (hh : 0 < h) (i : Slot q) :
    (G.table (Links.root hh i)).keep i = h :=
  le_antisymm (TracePlan.cap ..) ((root_mark hh).mp (Net.on .refl))

def Net.Covers (G : Net m q h) (E : Evidence m q h) :=
  (∀ a, Links.stop E a → G.halt a) ∧ (∀ a b, edge false E a b → G.link a b)

theorem Net.valid (ok : G.Open a) (cov : G.Covers E) : E.Valid (G.table a) := by
  apply valid_pack
  intro b mem
  have path := Net.mem.mp mem
  by_contra no
  rcases fail_step no with bad|⟨c,link,miss⟩
  · exact ok b path (cov.1 b bad)
  exact miss (Net.on (path.tail (cov.2 b c link)))

def unionGraph (C : Set (Evidence m q h)) : Net m q h where
  link a b := ∃ E ∈ C, edge false E a b
  halt a := ∃ E ∈ C, Links.stop E a

theorem covers (mem : E ∈ C) : (unionGraph C).Covers E :=
  ⟨fun _ bad ↦ ⟨E,mem,bad⟩,fun _ _ link ↦ ⟨E,mem,link⟩⟩

def Good (C : Set (Evidence m q h)) := ∀ E ∈ C, Regular E

theorem Good.sub (ok : Good C) (sub : D ⊆ C) : Good D :=
  fun E mem ↦ ok E (sub mem)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
