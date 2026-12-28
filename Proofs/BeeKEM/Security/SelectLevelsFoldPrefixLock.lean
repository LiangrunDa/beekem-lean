module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixLookup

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

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

variable {C : Policy m q} {X : Transcript (User m) → Prop}

structure Correct (hh : 0 < h) (k : Nat) (i : Slot q) (C : Policy m q)
    (t : Transcript (User m)) : Prop where
  on : ∀ b ∈ Cuts.initial hh i t, C.initial b = true
  off : ∀ b ∈ LeafChoice.blocked k t, C.initial b = false
  yes : ∀ j ∈ Cuts.old hh i t, C.rows t j = true
  no : ∀ j ∈ Cuts.held k i t, C.rows t j = false

theorem correct_iff : Correct hh k i C t ↔ C.misses hh k i t = 0 := by
  rw [Policy.misses_zero]
  simp only [need,avoid,Sum.forall,inl_mem_disjSum,inr_mem_disjSum]
  exact ⟨fun h ↦ ⟨⟨h.on,h.yes⟩,h.off,h.no⟩,fun ⟨⟨u,v⟩,x,y⟩ ↦ ⟨u,x,v,y⟩⟩

theorem correct_of (ok : Covers (C.atLog t) hh k i t) : Correct hh k i C t :=
  correct_iff.mpr (Policy.correct_of_covers ok)

def lock (i : Slot q) (C : Policy m q) : Policy m q where
  initial b := decide (b ∈ univ.filter (fun x ↦ C.initial x = true))
  rows t j := decide (j = i ∨ j < i ∧ j ∈ univ.filter (fun l ↦ C.rows t l = true))
  past j t r same := by simp only [mem_filter,C.past j t r same]

theorem lock_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers ((lock i C).atLog t) hh k i t ↔ Correct hh k i C t := by
  let A := univ.filter fun x ↦ C.initial x = true
  let J := univ.filter fun l ↦ C.rows t l = true
  change Covers (Cuts.mask i A J) hh k i t ↔ _
  rw [Covers,Cuts.free_iff,Cuts.contains_iff run hit.2.2,disjoint_comm (a := A),
    disjoint_comm (a := J)]
  simp only [A,J,disjoint_left,subset_iff,mem_filter,mem_univ,true_and,Bool.not_eq_true]
  exact ⟨fun ⟨⟨x,_,y⟩,u,v⟩ ↦ ⟨u,x,v,y⟩,fun c ↦
    ⟨⟨c.off,Cuts.target_permitted run hit,c.no⟩,c.on,c.yes⟩⟩

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
