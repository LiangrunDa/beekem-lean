module

public import Proofs.BeeKEMVariants.D1.Paths.AccessReport

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}
open D1Ring

theorem Wallet.stale {w : Wallet Q β} {ptr : Pointer}
    (found : D1Traverse.get w.tags j = some ptr)
    (old : k ≤ w.ring.head.count-1-ptr.serial) :
    w.scan k j = (none,2) := by
  dsimp only [Wallet.scan]
  rw [found]
  dsimp only [pointerCode,D1Ring.run,D1Ring.seek]
  rw [ite_eq_right (fun h ↦ old.not_gt h.1.2)]
  rfl

noncomputable section
variable (tr)

theorem issued (k : ℕ) (le : n ≤ Q) (sched : Schedule tr x order n)
    (lo : q.val < n)
    (mine : ((tr.idx q).event (tr.cmd q)).bind Event.row = some x) :
    let e := allocation tr x order n q.pos
    let id := e (tr.idx q).state.hist.rank
    let before := (online tr x order q.val q.pos k).privateKeys
    let now := (online tr x order n q.pos k).privateKeys
    let p := ticket before.ring
    get now.tags id.val = some p ∧ p.serial = (personal tr q.val x).card ∧
      deref (min k Q) now.ring p =
        if now.ring.head.count-1-p.serial < k then some (some (tr.lane (member M q)).1.pair.2)
        else none := by
  intro e id before now p
  have previous : Schedule tr x order q.val := fun b hb ↦ sched b (hb.trans lo)
  have prior := steady tr (min k Q) x q.val q.isLt.le (distinct q.isLt.le previous q.pos)
  have after := steady tr (min k Q) x n le (distinct le sched q.pos)
  obtain ⟨m,serial,read,stored⟩ := D1Ring.receipt tr (min k Q) mine lo le
  have stamp : p = ticket (stream tr (min k Q) x q.val).ring := by
    change ticket (account tr _ _ x q.val).ring = _
    rw [prior.cells]
    rfl
  have marked := after.mark _ (show ((stream tr (min k Q) x n).mark
    (tr.idx q).state.hist.rank).isSome from by rw [m]; rfl)
  rw [stamp]
  refine ⟨marked.trans m,serial,?_⟩
  have cells : now.ring = strip (stream tr (min k Q) x n).ring := after.cells
  rw [cells,strip_deref,read,stored]
  have head : (strip (stream tr (min k Q) x n).ring).head =
      (stream tr (min k Q) x n).ring.head := rfl
  rw [head]
  have size := stream_history tr le x
  have width := stream_count tr (min k Q) le x
  split_ifs <;> first | rfl | omega

theorem expired_reads (k : ℕ) (le : n ≤ Q) (sched : Schedule tr x order n)
    (got : i ∈ (tr.base n).state.hist.inbox x)
    (key : (D1Correct.historical (tr.base n).state.hist i).key x = some j)
    (old : k ≤ D1Recovery.age (tr.base n).state.hist i x) (pos : 0 < Q) :
    let e := allocation tr x order n pos
    let w := (online tr x order n pos k).privateKeys
    w.scan (min k Q) (e j).val = (none,2) := by
  intro e w
  have mem := (tr.base n).state.hist.sub x got
  obtain ⟨ptr,mark⟩ := mark_exists tr (min k Q) le mem key
  have saved := steady tr (min k Q) x n le (distinct le sched pos)
  have here := saved.mark j (by rw [mark]; rfl)
  apply Wallet.stale (ptr := ptr) (here.trans mark)
  rw [saved.cells]
  dsimp only [strip]
  rw [historical_age tr le mem key mark]
  exact (min_le_left ..).trans old

end
end BeeKEMVariants.Dynamic.D1Access
