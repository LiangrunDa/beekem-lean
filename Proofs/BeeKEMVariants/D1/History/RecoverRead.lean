module

public import Proofs.BeeKEMVariants.D1.History.RecoverView

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Recover

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Stage Birth Heap

variable {Q M i n z : ℕ} {A : Type} {x u : Fin M} {q : Fin Q}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
    {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {a : Variants.C1.Event (Fin M)}

section
variable {α β γ : Type} (run : Trace Q M α β γ A)

def localData (n : ℕ) (x : Fin M) :=
  (run.step n).value.app.data.snapshot x (heldAt run n x)

theorem response_snapshot (expose : (run.idx q).plan (run.cmd q) = .expose x) (y : Option γ) :
    Stage.response (run.app q).data (run.cmd q) (run.patch q)
      (contents run.k (run.idx q) q (run.cmd q) (run.keys q)) y =
        .snapshot (localData run q.val x) := by
  have h : (run.app q).data.idx.plan (run.cmd q) = .expose x := expose
  simp only [Stage.response,h,expose_held run expose,localData]
  rw [show (run.app q).data = (run.step q.val).value.app.data from (run.same q).1]

theorem later_history (pub : run.Posted q a) (after : q.val < n) (le : n ≤ Q) :
    ((run.idx q).state.hist.publish a).Extends (run.base n).state.hist := by
  have ext := (run.later (n := q.val+1) after le).hist
  rw [run.ending,Trace.after,(Stage.Index.send q pub).1] at ext
  exact ext

theorem frame_eq (pub : run.Posted q a) (after : q.val < n) (le : n ≤ Q) :
    (run.base n).book (run.idx q).state.hist.rank = run.frame q := by
  have mem := (later_history run pub after le).seen (Finset.mem_insert_self ..)
  obtain ⟨b,_,prev,eq,book,_⟩ := from_history run q n le _ mem
  have f := run.birth prev
  rw [eq,run.birth pub] at f
  rw [book,Option.some.inj f]

end

def readAt (n : ℕ) (x : Fin M) (i : ℕ) :=
  resume p.program W z (message S z) (localData tr n x) x
    (snapshot_coherent _ _ _) i

theorem read_eq (honest : tr.lane = lane S z X) (le : n ≤ Q) (q : Fin Q)
    (x : Fin M) (i : ℕ) :
    readAt p tr n x i =
      let h := (tr.base n).state.hist
      D1Recovery.read p.program z h.dag h.event (h.inbox x) i x (position h i)
        (slice W z M (pickAt tr n i)) (D1Recovery.store h x tr.k
          (D1Recovery.leafWords (tag Q M) p.program z (tapes S z tr.flags q q X))) := by
  unfold readAt localData
  rw [resume_eq]
  dsimp only
  rw [held_store p tr honest le x q]
  rfl

theorem held_limit (n : ℕ) (x : Fin M) :
    (localData tr n x).held.length ≤ tr.k := by
  change (heldAt tr n x).length ≤ _
  simp only [heldAt,List.length_map,D1Recovery.ids,Retention.keep,List.length_take]
  exact min_le_left _ _

theorem read_iff (honest : tr.lane = lane S z X) (le : n ≤ Q)
    (mem : i ∈ (tr.base n).state.hist.seen) (x : Fin M) :
    let h := (tr.base n).state.hist
    (readAt p tr n x i).isSome = true ↔ i ∈ h.inbox x ∧ (h.event i).row.isSome ∧
      Active h.dag h.event (h.dag.atEvent i) x ∧ D1Recovery.age h i x < tr.k := by
  obtain ⟨b,_,_,_⟩ := (tr.sound n le).old mem
  rw [read_eq p tr honest le b]
  exact D1Recovery.read_iff (.refl _) mem ((tr.sound n le).cat _ mem) (index_trace tr le mem)
    _ _ _ _ _ _

theorem read_path (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (le : n ≤ Q) (got : i ∈ (tr.base n).state.hist.inbox x)
    (row : ((tr.base n).state.hist.event i).row = some u)
    (found : lookup tr.flags i = some q)
    (old : Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
      ((tr.base n).state.hist.dag.atEvent i) x) :
    let h := (tr.base n).state.hist
    let v := (tr.base n).book i
    ∃ j ∈ leaves v.n, v.nodes j = .leaf (tag Q M (source old)) ∧
      readAt p tr n x i = (if D1Recovery.age h i x < tr.k
        then some (List.ofFn (word S z X q), Nat.log 2 j + 1) else none) ∧
      Nat.log 2 j + 1 ≤ Nat.clog 2 v.n + 1 := by
  have mem := (tr.base n).state.hist.sub x got
  have live : ((tr.base n).state.hist.event i).row.isSome := by rw [row]; rfl
  have ok := ready tr ordinary honest q le mem live found
  have fit := (tr.sound n le).cat i mem
  obtain ⟨j,hj,he⟩ := fit.locate (Roster.mem_event.mpr ⟨x,old,rfl⟩)
  refine ⟨j,hj,he,?_⟩
  rw [read_eq p tr honest le q]
  exact D1Recovery.read_path p (tapes S z tr.flags q q X) (word S z X q)
    (.refl _) mem got row old fit (index_trace tr le mem) hj he _ _
    (ok.paths p tr.hm fit j hj) rfl tr.k

theorem read_posted (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (pub : tr.Posted q a) (row : a.row = some u) (after : q.val < n) (le : n ≤ Q)
    (x : Fin M) :
    let g := (tr.idx q).state.hist
    let h := (tr.base n).state.hist
    let result := readAt p tr n x g.rank
    (localData tr n x).held.length ≤ tr.k ∧
      (result.isSome = true ↔ g.rank ∈ h.inbox x ∧
        Active (g.publish a).dag (g.publish a).event (Roster.post g a) x ∧
        D1Recovery.age h g.rank x < tr.k) ∧
      (∀ w c, result = some (w,c) →
        w = List.ofFn (word S z X q) ∧ 0 < c ∧ c ≤ Nat.clog 2 (tr.frame q).n + 1) := by
  intro g h result
  have old : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
  have ext : (g.publish a).Extends h := later_history tr pub after le
  have mem : g.rank ∈ h.seen := ext.seen old
  have hr : (h.event g.rank).row = some u := by
    rw [ext.event _ old,History.publish_event,row]
  have success : result.isSome = true ↔ g.rank ∈ h.inbox x ∧
      Active h.dag h.event (h.dag.atEvent g.rank) x ∧ D1Recovery.age h g.rank x < tr.k := by
    have iff := read_iff p tr honest le mem x
    dsimp only at iff
    rw [hr] at iff
    simpa only [Option.isSome_some,true_and] using iff
  refine ⟨held_limit tr n x,?_,?_⟩
  · rw [success,ext.active_event old]
    rfl
  intro w c eq
  obtain ⟨got,act,recent⟩ := success.mp (by rw [eq]; rfl)
  obtain ⟨j,_,_,value,cost⟩ := read_path p tr ordinary honest le got hr (tr.birth pub) act
  rw [ite_eq_left recent] at value
  rw [frame_eq tr pub after le] at cost
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans value))
  exact ⟨rfl,Nat.succ_pos _,cost⟩

theorem sender_now (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (pub : tr.Posted q a) (row : a.row = some u) (hk : 0 < tr.k) :
    let g := (tr.idx q).state.hist
    ∃ c, readAt p tr (q.val+1) u g.rank = some (List.ofFn (word S z X q),c) ∧
      0 < c ∧ c ≤ Nat.clog 2 (tr.frame q).n + 1 := by
  intro g
  obtain ⟨_,_,_,permit⟩ := Stage.Index.origin pub
  have eq : (tr.base (q.val+1)).state.hist = g.publish a := by
    rw [tr.ending,Trace.after,(Stage.Index.send q pub).1]
  have who := Event.author_of_row row
  have now : Roster.post g a = (g.publish a).inbox u := by
    rw [Roster.post,g.publish_slice,who]
  have mine : g.rank ∈ (g.publish a).inbox u := by
    rw [← now]
    exact Finset.mem_insert_self ..
  have act : Active (g.publish a).dag (g.publish a).event (Roster.post g a) u := by
    rw [← who]
    exact Roster.author_active permit
  obtain ⟨_,ok,value⟩ := read_posted p tr ordinary honest pub row (Nat.lt_succ_self _) q.isLt u
  have yes := ok.mpr (by
    rw [eq]
    refine ⟨mine,act,?_⟩
    change D1Recovery.age (g.publish a) g.rank u < tr.k
    simp [D1Recovery.age,← now,Roster.post,hk])
  obtain ⟨⟨w,c⟩,result⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨rfl,lo,hi⟩ := value _ _ result
  exact ⟨c,result,lo,hi⟩

end BeeKEMVariants.Dynamic.Recover
end
