module

public import Proofs.BeeKEM.Security.SelectLevelsPaddingProject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {Q : Nat} (le : q ≤ Q)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (x : Draw P m Q h)

local notation "D" => generate m q h hh K e
local notation "J" => generate m Q h hh K e

theorem path (i : Slot q) (u : User m) (t : Tree (User m) P) (pf : t.Perfect)
    (reachable : ∀ l < t.depth, ∀ p ∈ layerPeers t u (tape hh (project le x) i) l,
      p ∈ List.ofFn (prior i (table (project le x)))) :
    (t.plan K u (tape hh (project le x) i)).path =
      (t.plan K u (tape hh x (Collect.slot le i))).path := by
  change Patch.mk _ _ = Patch.mk _ _
  apply congrArg₂ Patch.mk
  · rw [Tree.plan_personal,Tree.plan_personal,key]
  apply List.reverse_injective
  apply List.ext_getElem?
  intro l
  by_cases lt : l < t.depth
  · rw [plan_layer pf K u _ lt,plan_layer pf K u _ lt,key,key,← peers]
    unfold Version.wrap
    congr 2
    exact List.map_congr_left fun p mem ↦ by rw [coins le hh x i _ (reachable _ lt p mem)]
  rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
    simpa only [List.length_reverse, Tree.plan_length pf] using le_of_not_gt lt

variable (k : Nat) (B : Player P n m)
    (queries : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) ≤ h)

include queries room

theorem reachable :
    ((D).publicInputs (project le x)).OpenMulti k B (fun p ↦
      p.tree.Perfect ∧ p.op ≤ q+1 ∧
      ∀ l < p.tree.depth, ∀ a ∈ layerPeers p.tree p.author (tape hh (project le x) (Repeated.slot q p.op)) l,
        a ∈ List.ofFn (prior (Repeated.slot q p.op) (table (project le x)))) (fun _ _ ↦ True) := by
  have all : ((D).publicInputs (project le x)).OpenMulti k B (Range.Located (D) (project le x))
      (fun _ _ ↦ True) := Range.open_roots (s := (none,∅)) (fun _ eq ↦ nomatch eq)
  apply (all.bounded queries).roots_mono
  rintro p ⟨⟨pf,depth,src⟩,bound⟩
  have ok := depth.trans ((Nat.clog_mono_right 2 (show p.op-1+2 ≤ q+2 by omega)).trans room)
  exact ⟨pf,bound,fun _ lt _ mem ↦ Correct.peer_mem hh src ok bound lt mem⟩

theorem tree :
    ((D).publicInputs (project le x)).tree B k = ((J).publicInputs x).tree B k := by
  have many := reachable le hh K e x k B queries room
  refine many.tree_eq rfl (fun p ok ↦ ?_) (fun _ _ _ ↦ rfl)
  have eq := path le hh K x (Repeated.slot q p.op) p.author p.tree ok.1 ok.2.2
  rw [slot_eq le ok.2.1] at eq
  exact eq

theorem views (f : Transform (Draw P m q h) n) (g : Transform (Draw P m Q h) n)
    (same : ∀ j ≤ q+1, f (project le x) j = g x j) :
    (D).derivedView f (fun _ ↦ B) k (project le x) = (J).derivedView g (fun _ ↦ B) k x := by
  have many := reachable le hh K e x k B queries room
  unfold Data.derivedView
  dsimp only
  rw [← tree le hh K e x k B queries room]
  apply many.tree_roots.fill_eq
  intro p ok
  rw [same _ ok.2.1]
  simp only [Data.rootOutput,generate,key,slot_eq le ok.2.1]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding
