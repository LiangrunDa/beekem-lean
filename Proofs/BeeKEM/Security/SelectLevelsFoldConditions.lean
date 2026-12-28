module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEncoder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

open LeafChoice (blocked)

def need (hh : 0 < h) (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) :=
  (Cuts.initial hh i t).disjSum (Cuts.old hh i t)

def avoid (k : Nat) (i : Slot q) (t : Transcript (User m)) : Finset (Coord m q) :=
  (blocked k t).disjSum (Cuts.held k i t)

theorem full_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Cuts.Full hh k i t ↔ Disjoint (need hh i t) (avoid k i t) := by
  rw [Cuts.full_iff run hit,disjoint_left,disjoint_left,disjoint_left]
  simp only [need,avoid,Sum.forall,inl_mem_disjSum,inr_mem_disjSum]

namespace Encoder

variable (D : Encoder m q N) (hh : 0 < h) (k : Nat) (i : Slot q)
    (T : Finset (User N)) (t : Transcript (User m))

def invert := changeSet (D.label t) (need hh i t) (avoid k i t)

def keep := changeSet (D.label t) (avoid k i t) (need hh i t)

def consistent := Disjoint (D.invert hh k i t) (D.keep hh k i t)

def cost := Separator.fee (D.invert hh k i t) (D.keep hh k i t)

theorem required :
    (∀ c ∈ need hh i t, Signal.apply (D.label t c) T = true) ↔
      Cuts.initial hh i t ⊆ D.initials T ∧ Cuts.old hh i t ⊆ D.rows T t := by
  simp only [need,Sum.forall,inl_mem_disjSum,inr_mem_disjSum,label,Sum.elim_inl,
    Sum.elim_inr,subset_iff,initials,rows,mem_filter,mem_univ,true_and]

theorem excluded :
    (∀ c ∈ avoid k i t, Signal.apply (D.label t c) T = false) ↔
      Disjoint (D.initials T) (blocked k t) ∧ Disjoint (D.rows T t) (Cuts.held k i t) := by
  rw [disjoint_comm (a := D.initials T),disjoint_comm (a := D.rows T t)]
  simp only [avoid,Sum.forall,inl_mem_disjSum,inr_mem_disjSum,label,Sum.elim_inl,
    Sum.elim_inr,disjoint_left,initials,rows,mem_filter,mem_univ,true_and,Bool.not_eq_true]

theorem covered_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers ((D.policy i T).atLog t) hh k i t ↔
      D.invert hh k i t ⊆ T ∧ Disjoint T (D.keep hh k i t) := by
  rw [invert,keep,← set_iff,D.required,D.excluded,D.selected,Covers,Cuts.free_iff,
    Cuts.contains_iff run hit.2.2]
  have target := Cuts.target_permitted run hit
  exact ⟨fun ⟨⟨left,_,right⟩,x,y⟩ ↦ ⟨⟨x,y⟩,left,right⟩,
    fun ⟨⟨x,y⟩,left,right⟩ ↦ ⟨⟨left,target,right⟩,x,y⟩⟩

theorem exists_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (∃ T, Covers ((D.policy i T).atLog t) hh k i t) ↔ D.consistent hh k i t := by
  simp only [D.covered_iff hh k i _ t run hit]
  exact ⟨fun ⟨_,sub,disj⟩ ↦ disj.mono_left sub,fun ok ↦ ⟨_,Subset.rfl,ok⟩⟩

theorem full (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : D.consistent hh k i t) : Cuts.Full hh k i t := by
  obtain ⟨_,yes⟩ := (D.exists_iff hh k i t run hit).mpr ok
  exact Cuts.full_of_cover run hit yes

theorem covered (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : D.consistent hh k i t) (cheap : D.cost hh k i t ≤ L) :
    ∃ a, Covers ((D.policy i (FilterBook.book N L a)).atLog t) hh k i t := by
  obtain ⟨a,sub,off⟩ := Cuts.separates ok cheap
  exact ⟨a,(D.covered_iff hh k i _ t run hit).mpr ⟨sub,off⟩⟩

end Encoder

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
