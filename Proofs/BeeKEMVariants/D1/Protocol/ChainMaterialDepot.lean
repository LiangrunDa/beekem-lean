module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialAppend
public import Proofs.BeeKEMVariants.D1.Index.DirectoryExecute

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

abbrev Depot (M : ℕ) := Directory.Depot M Unit

def zero : Directory.Memory :=
  ⟨fun _ ↦ #[],fun _ ↦ ⟨0,.leaf 0,.leaf 0⟩⟩

def empty (M : ℕ) : Depot M :=
  Directory.Depot.empty zero (fun _ ↦ Directory.Heap.empty zero) (fun _ ↦ none)

def pushOne (d : Depot M) (p : Meta.Item M) := (d.dispatch p).state

def storeAt (n : ℕ) (x : Fin M) :=
  (list tr ((tr.base n).state.hist.inbox x)).foldl pushOne (empty M)

theorem fold {a : Book M} {d : Depot M} (ok : a.Valid) (layout : Directory.Depot.Layout a d)
    (ps : List (Meta.Item M)) :
    Directory.Depot.Layout (ps.foldl advance a) (ps.foldl pushOne d) := by
  induction ps generalizing a d with
  | nil => exact layout
  | cons p ps ih =>
    obtain ⟨next,valid⟩ := Directory.Depot.dispatch_eq layout ok p
    exact ih valid next.layout

theorem layout (n : ℕ) (x : Fin M) : Directory.Depot.Layout (held tr n x) (storeAt tr n x) :=
  fold (Directory.Archive.valid_empty _ _) (Directory.Depot.initial _ _ _) _
theorem delivered {a : Book M} {d : Depot M} (ok : a.Valid)
    (agree : Directory.Depot.Layout a d) (ps : List (Meta.Item M))
    (bound : n ≤ Q) (orig : Directory.Archive.Origin (Meta.pool tr n) a)
    (actual : ∀ p ∈ ps, Meta.pool tr n p)
    (done : (a.applyAll ps).1.isSome) :
    (d.applyAll ps).1 = some (ps.foldl pushOne d) ∧
    (d.applyAll ps).2 ≤ 54 * Directory.Archive.charged ps + 1 := by
  induction ps generalizing a d with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p ps ih =>
    obtain ⟨step,valid⟩ := Directory.Depot.dispatch_eq agree ok p
    have reg := Directory.Archive.dispatch_spec ok orig (Material.consistent tr bound)
      (actual p (List.mem_cons_self ..))
    rw [Directory.Archive.applyAll] at done
    have yes : (a.dispatch p).success = true := by
      by_contra bad
      rw [ite_eq_right bad] at done
      contradiction
    rw [ite_eq_left yes] at done
    obtain ⟨after,price⟩ := ih valid step.layout reg.origin
      (fun y mem ↦ actual y (List.mem_cons_of_mem _ mem)) done
    simp only [Directory.Depot.applyAll,step.success,yes,ite_true]
    refine ⟨after,?_⟩
    rw [step.frames,Directory.Archive.charged,List.map_cons,List.sum_cons]
    have paid := reg.cost
    have refs := Directory.Archive.refs_le p
    unfold Directory.Archive.charged at price
    omega
theorem prior (all : Direct tr n) (last : n ≤ Q) (le : q.val ≤ n) (x : Fin M) :
    Correct tr n ((tr.base q.val).state.hist.inbox x) := by
  have link := (Home.progress tr le last).hist
  refine correct tr all last (((tr.base q.val).state.hist.sub x).trans link.seen) ?_
  intro i old
  rw [link.past i ((tr.base q.val).state.hist.sub x old)]
  exact (tr.base q.val).state.hist.localClosed x i old

theorem stored (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n) (x : Fin M) :
    let next := (storeAt tr q.val x).applyAll (incoming tr q x)
    next.1 = some (storeAt tr (q.val+1) x) ∧
    next.2 ≤ 54 * Directory.Archive.charged (incoming tr q x) + 1 := by
  have link := (Home.progress tr (Nat.le_succ q.val) q.isLt).hist
  have cut : (tr.base (q.val+1)).state.hist.dag.Closed
      ((tr.base q.val).state.hist.inbox x) := by
    intro i old
    rw [link.past i ((tr.base q.val).state.hist.sub x old)]
    exact (tr.base q.val).state.hist.localClosed x i old
  have sortedEq := Linear.sorted (back tr line lt last) (link.inbox x)
    ((tr.base (q.val+1)).state.hist.sub x) cut
  have eq : storeAt tr (q.val+1) x = (incoming tr q x).foldl pushOne (storeAt tr q.val x) := by
    rw [storeAt,list,sortedEq,List.map_append,List.foldl_append]
    rfl
  have prev := prior tr (direct tr line last) last lt.le x
  have clear := (advanced tr line last lt x).1
  dsimp only
  rw [eq]
  apply delivered tr prev.valid (layout tr q.val x) _ last prev.origin
  · intro p hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    rw [Finset.mem_sort] at hk
    have mem := (tr.base (q.val+1)).state.hist.sub x (Finset.mem_sdiff.mp hk).1
    exact (issued tr last ((Home.progress tr (show q.val+1 ≤ n from lt) last).hist.seen mem)).1
  unfold held at clear
  rw [clear]
  rfl
end Proofs.BeeKEM.Variants.C1.ChainMaterial
