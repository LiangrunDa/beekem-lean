module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialBook

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

theorem concat (a : Book M) (ps qs : List (Meta.Item M)) :
    (a.applyAll (ps ++ qs)).1 = (a.applyAll ps).1.bind (fun d ↦ (d.applyAll qs).1) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,Directory.Archive.applyAll,Directory.Archive.applyAll]
    dsimp only
    cases step : (a.dispatch p).success
    · rfl
    exact ih _

theorem built (all : Direct tr n) (last : n ≤ Q) (known : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s) :
    ((Directory.Archive.empty M Unit).applyAll (list tr s)).1 = some (book tr s) := by
  induction s using Finset.induction_on_max with
  | empty => simp [book,list,Directory.Archive.applyAll]
  | insert a s greater ih =>
    have mem := Finset.mem_insert_self a s
    have cut : (tr.base n).state.hist.dag.Closed s := by
      intro i hi j hj
      have lt := (tr.base n).state.hist.dag.ranked hj
      exact (Finset.mem_insert.mp (closed i (Finset.mem_insert_of_mem hi) hj)).resolve_left
        (lt.trans (greater i hi)).ne
    have sub := (Finset.subset_insert a s).trans known
    have ok := correct tr all last sub cut
    have full : (tr.base n).state.hist.dag.past a ⊆ s := by
      intro j prev
      exact (Finset.mem_insert.mp (closed a mem prev)).resolve_left
        ((tr.base n).state.hist.dag.ranked prev).ne
    have leg := Directory.Archive.dispatch_spec ok.valid ok.origin
      (Material.consistent tr last) (issued tr last (known mem)).1
    have ack := leg.ready.mpr (admission tr all last ok (known mem) full)
    rw [push tr greater,concat,ih sub cut,Option.bind_some,Directory.Archive.applyAll,
      ite_eq_left ack]
    change some _ = _
    unfold book
    rw [push tr greater,List.foldl_append]
    rfl

theorem suffix (line : Chain tr n) (last : n ≤ Q) (sub : s ⊆ u)
    (known : u ⊆ (tr.base n).state.hist.seen) (closed : (tr.base n).state.hist.dag.Closed u)
    (small : (tr.base n).state.hist.dag.Closed s) :
    ((book tr s).applyAll (list tr (u \ s))).1 = some (book tr u) := by
  have all := direct tr line last
  have eq : list tr u = list tr s ++ list tr (u \ s) := by
    rw [list,Linear.sorted line sub known small,List.map_append]
    rfl
  have ok := built tr all last known closed
  rw [eq,concat,built tr all last (sub.trans known) small,Option.bind_some] at ok
  exact ok
def fresh (q : Fin Q) (x : Fin M) :=
  (tr.base (q.val+1)).state.hist.inbox x \ (tr.base q.val).state.hist.inbox x

def incoming (q : Fin Q) (x : Fin M) := list tr (fresh tr q x)

theorem advanced (line : Chain tr n) (last : n ≤ Q) (lt : q.val < n) (x : Fin M) :
    ((held tr q.val x).applyAll (incoming tr q x)).1 = some (held tr (q.val+1) x) ∧
    (incoming tr q x).length = HotWire.committed tr q x := by
  have link := (Home.progress tr (Nat.le_succ q.val) q.isLt).hist
  have cut : (tr.base (q.val+1)).state.hist.dag.Closed
      ((tr.base q.val).state.hist.inbox x) := by
    intro i old
    rw [link.past i ((tr.base q.val).state.hist.sub x old)]
    exact (tr.base q.val).state.hist.localClosed x i old
  refine ⟨suffix tr (back tr line lt last) q.isLt (link.inbox x)
    ((tr.base (q.val+1)).state.hist.sub x) ((tr.base (q.val+1)).state.hist.localClosed x) cut,?_⟩
  rw [incoming,list,List.length_map,Finset.length_sort,fresh,HotWire.committed,tr.old]
theorem one (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) (src : Home.Origin tr q.val i b r e) :
    incoming tr q x = [.real (Meta.causal tr b e)] := by
  obtain ⟨_,_,_,_,cmd,_,out⟩ := Home.receive_source tr hit
  have card : (fresh tr q x).card = 1 := by
    rw [fresh,← tr.old]
    exact HotWire.ordinary_added tr hit full
  have inside : i ∈ fresh tr q x := by
    rw [cmd,Stage.Index.plan] at hit
    rw [fresh,← tr.old,Home.after_request tr cmd,(Ledger.receive_origin hit).2.2.2.2.2]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),out⟩
  obtain ⟨j,only⟩ := Finset.card_eq_one.mp card
  rw [only,Finset.mem_singleton] at inside
  rw [incoming,list,only,← inside,Finset.sort_singleton,List.map_cons,List.map_nil,emitted tr src]

theorem sent (pub : tr.Posted q e) :
    incoming tr q e.author = [.real (Meta.causal tr q e)] := by
  have card : (fresh tr q e.author).card = 1 := by
    rw [fresh,← tr.old]
    exact HotWire.sent_committed tr pub
  have inside : (tr.idx q).state.hist.rank ∈ fresh tr q e.author := by
    rw [fresh,← tr.old]
    have eq := Meta.history_eq tr pub
    rw [Meta.afterState] at eq
    rw [eq,History.publish_inbox]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,fun h ↦
      (tr.idx q).state.hist.fresh ((tr.idx q).state.hist.sub _ h)⟩
  obtain ⟨j,only⟩ := Finset.card_eq_one.mp card
  rw [only,Finset.mem_singleton] at inside
  have birth := (tr.certified q).born (u := tr.cmd q) rfl pub
  change (tr.idx q).event (tr.cmd q) = some e at pub
  rw [incoming,list,only,← inside,Finset.sort_singleton,List.map_cons,List.map_nil]
  simp only [item,birth,Option.bind_eq_bind,Option.bind_some,pub,Option.pure_def,
    Option.getD_some]
end Proofs.BeeKEM.Variants.C1.ChainMaterial
