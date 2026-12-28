module

public import Proofs.BeeKEMVariants.D1.Paths.AccessTransition

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

def online (tr : Stage.Trace Q M α β γ A) (x : Fin M)
    (order : Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) (k : ℕ) :=
  localDevice tr (allocation tr x order n pos) x order n k

theorem online_zero (tr : Stage.Trace Q M α β γ A) (x : Fin M)
    (order : Fin Q → List ℕ) (pos : 0 < Q) (k : ℕ) :
    online tr x order 0 pos k = Device.start Q M α β γ := rfl

theorem online_step (sched : Schedule tr x order (q.val+1)) (k : ℕ) :
    let e := allocation tr x order (q.val+1) q.pos
    online tr x order (q.val+1) q.pos k =
      (online tr x order q.val q.pos k).step x k (delta tr e x q (order q)) := by
  intro e
  have prior : Schedule tr x order q.val := fun b lt ↦ sched b (lt.trans q.val.lt_succ_self)
  have frozen := state_eq q.isLt.le prior k
    (fun j hj ↦ stable q.isLt sched q.pos q.val.le_succ hj)
  rw [online,local_step,frozen]
  rfl

theorem received_delta (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (before : Device Q M α β γ) (k : ℕ) (e : ℕ → Fin Q) :
    before.step x k (delta tr e x q [i]) =
      ⟨before.names.insert (Head.LocalName.address (tr.base (q.val+1)).state i) (e i),
       before.records.applyOne x (item tr e (q.val+1) i),before.privateKeys⟩ := by
  have off : own tr e x q = none := by rw [own,Stage.Index.event,hit]; rfl
  rw [delta,off]
  rfl

theorem slot_number (sched : Schedule tr x order (q.val+1)) (singleton : order q = [i]) :
    (allocation tr x order (q.val+1) q.pos i).val =
      ((tr.idx q).state.hist.inbox x).card := by
  have here : i ∈ order q := by rw [singleton]; simp
  have assign := counter (q := q) q.isLt sched q.pos q.val.lt_succ_self here
  rw [singleton,List.idxOf_cons_self,Nat.add_zero] at assign
  rw [tr.old]
  exact assign

theorem one_step (sched : Schedule tr x order (q.val+1)) (singleton : order q = [i]) (k : ℕ) :
    let e := allocation tr x order (q.val+1) q.pos
    online tr x order (q.val+1) q.pos k =
      (online tr x order q.val q.pos k).step x k (delta tr e x q [i]) := by
  have next := online_step (q := q) sched k
  rw [singleton] at next
  exact next

theorem received_step (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (sched : Schedule tr x order (q.val+1)) (singleton : order q = [i]) (k : ℕ) :
    let e := allocation tr x order (q.val+1) q.pos
    let before := online tr x order q.val q.pos k
    online tr x order (q.val+1) q.pos k =
      ⟨before.names.insert (Head.LocalName.address (tr.base (q.val+1)).state i) (e i),
       before.records.applyOne x (item tr e (q.val+1) i),before.privateKeys⟩ := by
  have next := one_step (q := q) sched singleton k
  dsimp only at next
  rw [received_delta hit] at next
  exact next

end BeeKEMVariants.Dynamic.D1Access
