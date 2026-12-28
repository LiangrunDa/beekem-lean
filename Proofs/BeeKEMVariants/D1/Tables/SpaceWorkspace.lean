module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceMerge

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Buffers

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Maintained HistoryPull.Named

variable {Q M i : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {q : Fin Q} {x : Fin M}

theorem delayed_space (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (lag : ¬ Home.Ordinary tr q x i) (w : Link tr q) :
    let g := (tr.idx q).state.hist
    let r := people (g.receive x i) x
    let h := (gap g x i).card
    let as := restored tr q w (untouched tr.anchor) (names M) x i
    let site := (online tr q.val).sites x
    let z := pulled tr q w x i
    let a := (notes z).length
    2 ≤ h ∧ site.accept x as = site.batch x as ∧
      (site.batch x as).capacity = max site.capacity r ∧
      buffers z h a + workspace site x as ≤ 28*r + 31*h + 9*a + 19 := by
  intro g r h as site z a
  have supply := restored_ok tr hit w (untouched tr.anchor) (names M)
  have good := (round tr q).old.before tr x
  obtain ⟨_,_,_,_,_,_,fresh⟩ := Home.receive_source tr hit
  have many : 2 ≤ as.length := supply.more fresh lag
  have seen : i ∈ g.seen := by
    unfold g
    rw [tr.old]
    exact (reached tr hit).1
  obtain ⟨is,chain,eq,count⟩ := supply.chain seen
  have limit : 2 ≤ h := many.trans_eq supply.length
  have mem := lists good chain as eq
  rw [count] at mem
  have cap : (site.batch x as).capacity = max site.capacity r := by
    rw [show as = _ from eq]
    exact (good.batch chain).2.1
  refine ⟨limit,(batch_mode site x many).1,cap,?_⟩
  have scratch : workspace site x as ≤ 28*r + 21*h + 18 := mem
  have pull : buffers z h a ≤ 1 + 9*(h+a) + h := (pull_at tr hit w).2.peak
  omega

end BeeKEMVariants.Dynamic.Space.Buffers
