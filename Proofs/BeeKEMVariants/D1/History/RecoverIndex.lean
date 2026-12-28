module

public import Proofs.BeeKEMVariants.D1.History.RecoverPatch

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Recover

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Replay Stage Roster

variable {Q M i j n : ℕ} {q : Fin Q} {v : Stage.Version Q M}
    {α β γ A : Type} {g h : Variants.C1.History (Fin M)} {s : View}

def publicName : Symbol Q M → Symbol 1 M
  | .inl i => .inl i
  | .inr a => .inr (slot 0 (Stage.unpack a).2)

def scrub (v : Stage.Version Q M) : Stage.Version 1 M :=
  ⟨v.n, rename publicName ∘ v.nodes, v.dirty⟩

theorem names_eq (M : ℕ) (q : Fin Q) :
    publicName ∘ names M q = names M (0 : Fin 1) := by
  funext i
  simp [names, parent, publicName]

theorem scrub_scan (v : Stage.Version Q M) :
    D1Recovery.scan (tag 1 M) (scrub v).n (scrub v).nodes =
      D1Recovery.scan (tag Q M) v.n v.nodes := by
  funext k
  unfold D1Recovery.scan
  congr 1
  funext i
  simp only [scrub, Function.comp_apply]
  cases v.nodes i with
  | fork _ _ _ => rfl
  | leaf a =>
    cases a with
    | inr _ => rfl
    | inl j =>
      change decide ((Sum.inl j : Symbol 1 M) = Sum.inl k) =
        decide ((Sum.inl j : Symbol Q M) = Sum.inl k)
      simp

theorem scrub_find (v : Stage.Version Q M) (j : ℕ) : Stage.find (scrub v) j = Stage.find v j :=
  by rw [Stage.find, Stage.find, scrub_scan]

theorem scrub_edit (v : Stage.Version Q M) (q : Fin Q) (i : ℕ) (c : Change) :
    scrub (edit q i v c) = edit 0 i (scrub v) c := by
  cases c with
  | keep => rfl
  | grow => simp only [edit,scrub,rename_grow,names_eq]; rfl
  | replace _ => simp only [edit,scrub,rename_rotate,names_eq]; rfl
  | shrink _ => simp only [edit,scrub,rename_shrink,names_eq]

def priorVersion (g : Variants.C1.History (Fin M)) (s : View) : Option ℕ :=
  let j := g.dag.cut s
  if s = g.dag.atEvent j then some j else none

theorem prior_iff : priorVersion g s = some j ↔ s = g.dag.atEvent j := by
  constructor
  · unfold priorVersion
    dsimp only
    split
    · rename_i eq
      intro hit
      rw [← Option.some.inj hit]
      exact eq
    intro hit
    contradiction
  intro eq
  simp [priorVersion,eq,g.dag.cut_event]

theorem prior_mem (hit : priorVersion g s = some j) : j ∈ s := by
  rw [prior_iff.mp hit]
  exact Finset.mem_insert_self ..

theorem prior_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    priorVersion h s = priorVersion g s := by
  have back {j : ℕ} (he : priorVersion h s = some j) : priorVersion g s = some j := by
    rw [prior_iff, ← ext.atEvent (sub (prior_mem he))]
    exact prior_iff.mp he
  cases hh : priorVersion h s with
  | some k => exact (back hh).symm
  | none =>
    cases hg : priorVersion g s with
    | none => rfl
    | some k =>
      have hit : priorVersion h s = some k := by
        rw [prior_iff,ext.atEvent (sub (prior_mem hg))]
        exact prior_iff.mp hg
      exact hh.symm.trans hit

theorem address_stable (ext : g.Extends h) (sub : s ⊆ g.seen) (x : Fin M) :
    address h s x = address g s x := by
  have active : Policy.active h.dag h.event s x = Policy.active g.dag g.event s x := by
    rw [Bool.eq_iff_iff,Policy.active_iff,Policy.active_iff,ext.active sub]
  simp only [address, active, latest, ext.rows_eq sub]

theorem list_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    listAt h s = listAt g s := by
  have same : members h s = members g s := by
    ext x
    rw [mem_members, mem_members, ext.active sub]
  have keys : Stage.key h s = Stage.key g s := by
    funext x
    rw [Stage.key,Stage.key,Threshold.tau_stable ext sub]
  simp only [listAt,Stage.ordered,same,keys,latest,ext.rows_eq sub]

def change (g : Variants.C1.History (Fin M)) (s : View) (v : Stage.Version 1 M) :
    Variants.C1.Event (Fin M) → Change
  | .join _ => .grow
  | .grant .. => .keep
  | .update x => .replace (Stage.find v ((address g s x).getD 0))
  | .remove _ x => (address g s x).elim .keep fun j ↦ .shrink (Stage.find v j)

theorem change_stable (ext : g.Extends h) (sub : s ⊆ g.seen)
    (v : Stage.Version 1 M) (a : Variants.C1.Event (Fin M)) :
    change h s v a = change g s v a := by
  cases a <;> simp [change,address_stable ext sub]

theorem change_author (v : Stage.Version Q M) (a : Variants.C1.Event (Fin M)) :
    change g (g.inbox a.author) (scrub v) a = Stage.action g v a := by
  cases a <;> simp [change,Stage.action,Event.author,scrub_find]

def layout (g : Variants.C1.History (Fin M)) (i : ℕ) : Stage.Version 1 M :=
  match _hv : priorVersion g (g.dag.past i) with
  | none =>
    let xs := listAt g (g.dag.atEvent i)
    ⟨xs.length,Roster.rebuild (tag 1 M) (names M 0) xs,parents xs.length⟩
  | some j =>
    let v := layout g j
    edit 0 i v (change g (g.dag.past i) v (g.event i))
termination_by i
decreasing_by exact g.dag.ranked (prior_mem _hv)

theorem layout_stable (ext : g.Extends h) (mem : i ∈ g.seen) :
    layout h i = layout g i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have old := g.closed i mem
    have inside := g.dag.event_subset g.closed mem
    have same : priorVersion h (h.dag.past i) = priorVersion g (g.dag.past i) := by
      rw [ext.past i mem,prior_stable ext old]
    rw [layout]
    conv_rhs => rw [layout]
    split
    · rename_i miss
      split
      · rw [ext.atEvent mem,list_stable ext inside]
      rename_i j hit
      rw [same,hit] at miss
      contradiction
    rename_i j hit
    split
    · rename_i miss
      rw [same,miss] at hit
      contradiction
    rename_i k other
    rw [same] at hit
    obtain rfl : j = k := Option.some.inj (hit.symm.trans other)
    have past := prior_mem hit
    dsimp only
    rw [ext.past i mem, ext.event i mem,change_stable ext old,
      ih _ (g.dag.ranked past) (old past)]

private theorem source_prior (db : Stage.Book Q M) (x : Fin M) :
    Stage.sourceVersion db g x = (priorVersion g (g.inbox x)).map db := by
  simp only [Stage.sourceVersion,priorVersion]
  split <;> rfl

private theorem erase_reset (q : Fin Q) (a : Variants.C1.Event (Fin M)) :
    scrub (Stage.reset q g a) =
      let xs := listAt (g.publish a) ((g.publish a).dag.atEvent g.rank)
      (⟨xs.length,Roster.rebuild (tag 1 M) (names M 0) xs,parents xs.length⟩ :
        Stage.Version 1 M) := by
  simp only [Stage.reset,scrub,Roster.rebuild,rename_build,names_eq]
  rfl

theorem layout_publish (db : Stage.Book Q M) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (previous : ∀ j ∈ g.seen, layout g j = scrub (db j)) :
    layout (g.publish a) g.rank = scrub (Stage.publish db q g a) := by
  have ext := g.publish_extends a
  have same : priorVersion (g.publish a) ((g.publish a).dag.past g.rank) =
      priorVersion g (g.inbox a.author) := by
    rw [History.publish_past,prior_stable ext (g.sub a.author)]
  rw [layout,Stage.publish,source_prior]
  split
  · rename_i none
    rw [same] at none
    rw [none]
    exact (erase_reset q a).symm
  rename_i j hit
  rw [same] at hit
  have mem := g.sub a.author (prior_mem hit)
  rw [hit,Option.map_some]
  dsimp only
  rw [History.publish_past,History.publish_event,layout_stable ext mem,
    change_stable ext (g.sub a.author), previous j mem, change_author,scrub_edit]

variable (z : Trace Q M α β γ A)

theorem layout_trace (n : ℕ) (le : n ≤ Q) :
    ∀ i ∈ (z.base n).state.hist.seen, layout (z.base n).state.hist i =
      scrub ((z.base n).book i) := by
  induction n with
  | zero =>
    rw [Trace.base,z.start]
    intro i mem
    exact False.elim (Finset.notMem_empty _ mem)
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    have prev : ∀ i ∈ (z.idx q).state.hist.seen, layout (z.idx q).state.hist i =
        scrub ((z.idx q).book i) := by
      rw [z.old]
      exact ih q.isLt.le
    have ext := (Stage.Index.progress (z.idx q) q (z.cmd q)).hist
    rw [show n+1 = q.val+1 from rfl,z.ending,Trace.after]
    cases pub : (z.idx q).event (z.cmd q) with
    | none =>
      obtain ⟨eq,book,_⟩ := Stage.Index.pass q pub
      rw [eq,book]
      intro i mem
      rw [layout_stable ext mem,prev _ mem]
    | some a =>
      obtain ⟨eq,book⟩ := Stage.Index.send q pub
      rw [eq,book]
      intro i mem
      rcases Finset.mem_insert.mp mem with rfl | old
      · rw [Function.update_self,Stage.Index.work,pub]
        exact layout_publish _ _ _ prev
      rw [Function.update_of_ne ((z.idx q).state.hist.before old).ne,
        layout_stable ((z.idx q).state.hist.publish_extends a) old,prev _ old]

def position (g : Variants.C1.History (Fin M)) (i : ℕ) :=
  let v := layout g i
  D1Recovery.scan (tag 1 M) v.n v.nodes

theorem index_trace (le : n ≤ Q) (mem : i ∈ (z.base n).state.hist.seen) :
    let c := z.base n
    D1Recovery.Index (tag Q M) (c.book i).n (c.book i).nodes (position c.state.hist i) := by
  dsimp only [position]
  rw [layout_trace z n le i mem, scrub_scan]
  exact D1Recovery.scan_correct ((z.sound n le).cat i mem)

end BeeKEMVariants.Dynamic.Recover
end
