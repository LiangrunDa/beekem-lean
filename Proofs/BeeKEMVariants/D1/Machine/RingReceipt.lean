module

public import Proofs.BeeKEMVariants.D1.Machine.RingAccess

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage Birth

variable {Q M n k i j : ℕ} {q : Fin Q} {α β γ A : Type}
    (tr : Trace Q M α β γ A) {x : Fin M}

private theorem remembered (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x)
    (lo : q.val+1 ≤ n) (le : n ≤ Q) :
    let d := (full tr q.val x).length
    let xs := full tr n x
    d < xs.length ∧ xs[xs.length-1-d]? =
      some ((tr.idx q).state.hist.rank,some (tr.lane (member M q)).1.pair.2) := by
  dsimp only
  induction n,lo using Nat.le_induction with
  | base => simp [full_step,mine]
  | succ n _ ih =>
    obtain ⟨lt,entry⟩ := ih (Nat.le_of_succ_le le)
    rw [full_step tr (⟨n,le⟩ : Fin Q)]
    dsimp only
    split
    · rw [List.length_cons]
      refine ⟨Nat.lt_succ_of_lt lt,?_⟩
      have e : (full tr n x).length+1-1-(full tr q.val x).length =
          (full tr n x).length-1-(full tr q.val x).length+1 := by omega
      rw [e,List.getElem?_cons_succ]
      exact entry
    exact ⟨lt,entry⟩

theorem receipt (k : ℕ) (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x)
    (lo : q.val+1 ≤ n) (le : n ≤ Q) :
    let u := ticket (stream tr k x q.val).ring
    let s := stream tr k x n
    let id := (tr.idx q).state.hist.rank
    let value := some (tr.lane (member M q)).1.pair.2
    s.mark id = some u ∧ u.serial = (personal tr q.val x).card ∧
      deref k s.ring u = fetch k s.ring u.serial ∧
      fetch k s.ring u.serial =
        if s.ring.head.count-1-u.serial < k then some (id,value) else none := by
  have mark := mark_stable tr (mark_entry tr mine k) lo le
  have ok := stream_ok tr k le x
  obtain ⟨lt,entry⟩ := remembered tr mine lo le
  refine ⟨mark,stream_count tr k q.isLt.le x,(ok.routed _ _ mark).read,?_⟩
  simp only [ticket,ok.valid.fetch_eq,ok.valid.length,(stream_ok tr k q.isLt.le x).valid.length,
    entry,lt,true_and]

theorem stamped (k : ℕ) (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x)
    (lo : q.val+1 ≤ n) (le : n ≤ Q) :
    let u := ticket ((machine tr k q.val).privateState x)
    (machine tr k n).tags (tr.idx q).state.hist.rank = some (x,u) := by
  have h := (receipt tr k mine lo le).1
  rw [←projected tr k le x,←projected tr k q.isLt.le x] at h
  simp only [Store.project,forOwner] at h
  obtain ⟨⟨a,u⟩,hit,same⟩ := Option.bind_eq_some_iff.mp h
  split at same
  · rename_i owner
    rw [hit]
    exact congrArg (fun t ↦ some t)
      (Prod.ext owner (Option.some.inj same))
  contradiction

theorem receipt_codes (k : ℕ) (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x)
    (lo : q.val+1 ≤ n) (le : n ≤ Q) :
    let u := ticket ((machine tr k q.val).privateState x)
    let s := (machine tr k n).privateState x
    let v := if s.head.count-1-u.serial < k then
      some ((tr.idx q).state.hist.rank,some (tr.lane (member M q)).1.pair.2) else none
    Runs k (pointerCode k u) s s v 2 0 ∧ Runs k (fetchCode k u.serial) s s v 2 0 := by
  have h := receipt tr k mine lo le
  rw [←projected tr k le x,←projected tr k q.isLt.le x] at h
  let u := ticket ((machine tr k q.val).privateState x)
  let s := (machine tr k n).privateState x
  have left := pointer_cost k s u
  have right := fetch_cost k s u.serial
  have read : deref k s u = fetch k s u.serial := h.2.2.1
  rw [read] at left
  dsimp only [Store.project] at h
  dsimp only [s,u] at left right
  rw [h.2.2.2] at left right
  exact ⟨left,right⟩

end BeeKEMVariants.Dynamic.D1Ring
