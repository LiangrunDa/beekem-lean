module

public import Proofs.BeeKEM.Security.SelectLevelsHeightProject

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (x : Draw P m q (h+1))

local notation "D" => generate m q h hh K e
local notation "J" => generate m q (h+1) (Nat.succ_pos h) K e

theorem path (i : Slot q) (u : User m) (t : Tree (User m) P) (pf : t.Perfect) (le : t.depth ≤ h)
    (reachable : ∀ l < t.depth, ∀ p ∈ layerPeers t u (tape hh (project x) i) l,
      p ∈ List.ofFn (prior i (table (project x)))) :
    (t.plan K u (tape hh (project x) i)).path = (t.plan K u (tape (Nat.succ_pos h) x i)).path := by
  change Patch.mk _ _ = Patch.mk _ _
  apply congrArg₂ Patch.mk
  · rw [Tree.plan_personal,Tree.plan_personal,key hh x i (Nat.zero_le _)]
  apply List.reverse_injective
  apply List.ext_getElem?
  intro l
  by_cases lt : l < t.depth
  · have lh := lt.trans_le le
    rw [plan_layer pf K u _ lt,plan_layer pf K u _ lt,key hh x i lh.le,key hh x i lh,
      ← peers hh x i u t lh]
    unfold Version.wrap
    congr 2
    exact List.map_congr_left fun p mem ↦ by rw [coins hh x i lh (reachable _ lt p mem)]
  rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
    simpa only [List.length_reverse, Tree.plan_length pf] using le_of_not_gt lt

variable (k : Nat) (B : Player P n m)
    (queries : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) ≤ h)

include queries room

theorem reachable :
    ((D).publicInputs (project x)).OpenMulti k B (fun p ↦
      p.tree.Perfect ∧ p.tree.depth ≤ h ∧
      ∀ l < p.tree.depth, ∀ a ∈ layerPeers p.tree p.author (tape hh (project x) (Repeated.slot q p.op)) l,
        a ∈ List.ofFn (prior (Repeated.slot q p.op) (table (project x)))) (fun _ _ ↦ True) := by
  have all : ((D).publicInputs (project x)).OpenMulti k B (Range.Located (D) (project x))
      (fun _ _ ↦ True) := Range.open_roots (s := (none,∅)) (fun _ eq ↦ nomatch eq)
  apply (all.bounded queries).roots_mono
  rintro p ⟨⟨pf,depth,src⟩,bound⟩
  have le := depth.trans ((Nat.clog_mono_right 2 (show p.op-1+2 ≤ q+2 by omega)).trans room)
  exact ⟨pf,le,fun _ lt _ mem ↦ Correct.peer_mem hh src le bound lt mem⟩

theorem tree :
    ((D).publicInputs (project x)).tree B k = ((J).publicInputs x).tree B k := by
  have many := reachable hh K e x k B queries room
  exact many.tree_eq rfl (fun p ok ↦ path hh K x _ _ _ ok.1 ok.2.1 ok.2.2) (fun _ _ _ ↦ rfl)

theorem views (f : Transform (Draw P m q h) n) (g : Transform (Draw P m q (h+1)) n)
    (same : f (project x) = g x) :
    (D).derivedView f (fun _ ↦ B) k (project x) = (J).derivedView g (fun _ ↦ B) k x := by
  have many := reachable hh K e x k B queries room
  unfold Data.derivedView
  dsimp only
  rw [← tree hh K e x k B queries room]
  apply many.tree_roots.fill_eq
  intro p ok
  rw [same]
  simp only [Data.rootOutput,generate,key hh x _ ok.2.1]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height
