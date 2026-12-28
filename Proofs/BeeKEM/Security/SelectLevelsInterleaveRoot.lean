module

public import Proofs.BeeKEM.Security.SelectLevelsInterleavePath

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

theorem open_step : G.Open a ↔ ¬G.halt a ∧ ∀ b, G.link a b → G.Open b := by
  refine ⟨fun yes ↦ ⟨yes _ .refl,fun b e c path ↦ yes _ (path.head e)⟩,?_⟩
  rintro ⟨here,later⟩ b path
  rcases path.cases_head with eq|⟨c,e,tail⟩
  · exact eq ▸ here
  exact later c e b tail

def limit (hh : 0 < h) (d : Nat) : Fin h := ⟨min d (h-1),(min_le_right _ _).trans_lt (Nat.sub_lt hh Nat.one_pos)⟩

def Shallow (C : Set (Evidence m q h)) (i : Slot q) (d : Nat) :=
  ∀ E ∈ C, (E.inputs i).length ≤ d

variable {d : Nat}

theorem reduced {s : Finset (Address m q h)} (hh : 0 < h) (low : (E.inputs i).length ≤ d) :
    Links.demand E (Links.root hh i) s ↔ Links.demand E (focus i (limit hh d)) s := by
  constructor
  · rintro ⟨l,lt,xs,get,mem⟩
    have has := (List.getElem?_eq_some_iff.mp get).choose
    exact ⟨l,lt_min (has.trans_le low) lt,xs,get,mem⟩
  rintro ⟨l,lt,xs,get,mem⟩
  exact ⟨l,(lt_min_iff.mp lt).2,xs,get,mem⟩

theorem lower_root (hh : 0 < h) (low : Shallow C i d) :
    (unionGraph C).Open (Links.root hh i) ↔ (unionGraph C).Open (focus i (limit hh d)) := by
  rw [open_step,open_step]
  have halt : (unionGraph C).halt (Links.root hh i) ↔
      (unionGraph C).halt (focus i (limit hh d)) := by
    refine exists_congr fun E ↦ and_congr_right fun mem ↦ or_congr Iff.rfl ?_
    exact exists_congr fun _ ↦ and_congr (reduced hh (low E mem)) Iff.rfl
  have link (b : Address m q h) : (unionGraph C).link (Links.root hh i) b ↔
      (unionGraph C).link (focus i (limit hh d)) b := by
    refine exists_congr fun E ↦ and_congr_right fun mem ↦ and_congr Iff.rfl ?_
    exact exists_congr fun _ ↦ and_congr (reduced hh (low E mem)) Iff.rfl
  exact and_congr (not_congr halt) (forall_congr' fun b ↦ imp_congr_left (link b))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
