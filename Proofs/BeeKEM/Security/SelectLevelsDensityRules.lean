module

public import Proofs.BeeKEM.Security.SelectLevelsRowBoxClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near edits pending)
open Cover (touched)
open Levels.Retention (Good)
open RowBox (CloseTo changes)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {α : Type} [Fintype α]

open Links (localTest edge stop)

abbrev Rules (m q h : Nat) :=
  Finset (Address m q h) × Finset (Address m q h × Address m q h)

noncomputable def rules (E : Evidence m q h) : Rules m q h := by
  classical
  exact (univ.filter (stop E),univ.filter fun p ↦ edge false E p.1 p.2)

def Satisfies (D : Rules m q h) (M : Profile m q) : Prop :=
  ∀ a, M.mark a = true → a ∉ D.1 ∧ ∀ u, (a,u) ∈ D.2 → M.mark u = true

theorem valid_of_tests (cap : ∀ j, M.keep j ≤ h)
    (tests : ∀ a, M.mark a = true → localTest M a E) : E.Valid M := by
  refine ⟨fun x on ↦ tests (init x) on,fun j ↦ ?_⟩
  by_cases pos : 0 < M.keep j
  · let l : Fin h := ⟨M.keep j - 1,(Nat.sub_lt pos Nat.one_pos).trans_le (cap j)⟩
    have ok : E.Allows j M (l.val+1) :=
      tests (focus j l) (decide_eq_true (Nat.sub_lt pos Nat.one_pos))
    rwa [show l.val + 1 = M.keep j from Nat.sub_add_cancel pos] at ok
  exact ⟨fun p ↦ (pos p).elim,fun _ _ _ lt ↦ (pos (Nat.zero_lt_of_lt lt)).elim⟩

theorem valid_iff (cap : ∀ j, M.keep j ≤ h) :
    (Evidence.byLog q h k t).Valid M ↔ Satisfies (rules (Evidence.byLog q h k t)) M := by
  classical
  simp only [Satisfies,rules,mem_filter,mem_univ,true_and]
  constructor
  · intro ok a on
    have test := TracePlan.test_of_mark ok on
    exact ⟨fun bad ↦ Links.stop_blocks bad test,
      fun _ e ↦ Links.forced (Evidence.byLog_unique e) test⟩
  intro all
  apply valid_of_tests cap
  intro a on
  by_contra no
  obtain ⟨u,link,off⟩ := (Links.fail_step no).resolve_left (all _ on).1
  exact off ((all _ on).2 u link)

abbrev IndexSet (m q h : Nat) := Rules m q h × Slot q × Finset (Coord m q) ×
  Fin (Fintype.card (Coord m q)+1)

noncomputable def index (E : Evidence m q h) (i : Slot q) (T : Finset (Coord m q)) (R : Nat) :
    IndexSet m q h := (rules E,i,T,⟨min R T.card,Nat.lt_succ_of_le
      ((min_le_right _ _).trans (card_le_univ _))⟩)

def Accept (D : IndexSet m q h) (c : Seed m q h) : Prop :=
  ∃ V, Satisfies D.1 V ∧ V.keep D.2.1 = h ∧ (∀ j, V.keep j ≤ h) ∧
    (changes c V D.2.2.1).card ≤ D.2.2.2.val

theorem accept_iff :
    Accept (index (Evidence.byLog q h k t) i T R) c ↔ CloseTo (Evidence.byLog q h k t) i T R c := by
  constructor
  · rintro ⟨V,valid,deep,cap,small⟩
    exact ⟨V,⟨(valid_iff cap).mpr valid,deep,cap⟩,small.trans (min_le_left ..)⟩
  rintro ⟨V,⟨valid,deep,cap⟩,small⟩
  exact ⟨V,(valid_iff cap).mp valid,deep,cap,le_min small (card_filter_le ..)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density
