module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceStack
public import Proofs.BeeKEMVariants.D1.Tables.SpaceHot

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open HistoryPull

def buffers {V : Type} (z : Result V) (h a : ℕ) :=
  (z.order.length+1) + 2*z.order.length + z.order.length +
    z.first.length + z.order.length + z.transfer.length + z.reserve.length + (h+a) + h

structure Work {V P : Type} [DecidableEq V] (D : Source V P) (G : Graph V)
    (old : V → Bool) (root : V) (z : Result V) (h a : ℕ) : Prop where
  once : z.order.Nodup
  count : z.order.length = h+a
  first : z.first.length = h+a
  checked : z.probes = 1+HistoryPull.edges G z.order
  receive : z.transfer.length = z.reserve.length + (z.order.filter (pending D)).length
  filled : z.transfer.length + (z.order.filter (filled D)).length = h+a
  update : ∀ u, z.done u = true ↔ old u = true ∨ u ∈ z.order
  new : ∀ u ∈ z.order, old u = false
  stack : Stack.Fits G (h+a) 0 [root] ⟨old,0,[],[]⟩
  peak : buffers z h a ≤ 1 + 9*(h+a) + h

theorem batch {V P : Type} [DecidableEq V] {D : Source V P} {G : Graph V}
    {old : V → Bool} {root : V} {z : Result V} {h a : ℕ}
    (ok : HistoryPull.Exact D G old root z) (count : z.order.length = h+a)
    (safe : Stack.Fits G z.order.length 0 [root] ⟨old,0,[],[]⟩) :
    Work D G old root z h a := by
  obtain ⟨new,stored⟩ := ok.cells
  have first := ok.once.length_eq.trans count
  refine ⟨ok.nodup.1,count,first,ok.probes,new,stored.symm.trans count,
    ok.schedule.done,fun _ hv ↦ ok.schedule.fresh hv,count ▸ safe,?_⟩
  unfold buffers
  omega

open Maintained Head.LocalName HistoryPull.Named
variable {q : Fin Q} {i : ℕ} {x : Fin M}

theorem pull_at (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) (w : Link tr q) :
    let ok := (archive_ok tr q.val q.isLt.le w.auth w.localOK).1
    let z := pulled tr q w x i
    let st := (tr.base q.val).state
    let h := (gap (tr.idx q).state.hist x i).card
    (messages z).length = h ∧
    Work w.dir ok.graph (seen st x) (.inl (address st i)) z h (notes z).length := by
  dsimp only
  have got := (reached tr hit).1
  obtain ⟨ok,has⟩ := archive_ok tr q.val q.isLt.le w.auth w.localOK
  let st := (tr.base q.val).state
  have same : gap (tr.idx q).state.hist x i = st.hist.dag.atEvent i \ st.hist.inbox x := by
    rw [tr.old]
    ext
    simp only [gap,st,Finset.mem_sdiff,Finset.mem_union]
    tauto
  obtain ⟨events,count⟩ := ok.lengths (installed tr x q.val q.isLt.le ok) got (has i got)
  rw [same]
  refine ⟨events,batch (ok.exact_run (seen st x) (.inl (address st i))) count ?_⟩
  exact Stack.pull_fits w.dir Packet.refs ok.wf _ _

end BeeKEMVariants.Dynamic.Space
