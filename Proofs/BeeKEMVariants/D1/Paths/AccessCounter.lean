module

public import Proofs.BeeKEMVariants.D1.Paths.AccessSlots

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
variable {order : Fin Q → List ℕ} {m : ℕ}

theorem order_append (order : Fin Q → List ℕ) (early : m ≤ n) (le : n ≤ Q) :
    ∃ suffix, posted order n = posted order m ++ suffix := by
  induction early with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | @step b _ ih =>
    obtain ⟨xs,eq⟩ := ih (Nat.le_of_succ_le le)
    let u : Fin Q := ⟨b,le⟩
    exact ⟨xs ++ order u,by rw [posted_step order u,eq,List.append_assoc]⟩

theorem allocation_at (le : n ≤ Q) (sched : Schedule tr x order n)
    (pos : 0 < Q) (early : m ≤ n) (mem : i ∈ (tr.base m).state.hist.inbox x) :
    (allocation tr x order n pos i).val = (posted order m).idxOf i := by
  have old := listed (early.trans le) (show Schedule tr x order m from
    fun b lt ↦ sched b (lt.trans_le early))
  have inside : i ∈ posted order m := List.mem_toFinset.mp (old.1.symm ▸ mem)
  have seen := (tr.base n).state.hist.sub x ((tr.later early le).hist.inbox x mem)
  obtain ⟨tail,eq⟩ := order_append order early le
  rw [allocated le sched pos seen,complete,eq,List.append_assoc,List.idxOf_append_of_mem inside]

theorem stable (le : n ≤ Q) (sched : Schedule tr x order n) (pos : 0 < Q)
    (early : m ≤ n) (mem : i ∈ (tr.base m).state.hist.inbox x) :
    allocation tr x order n pos i = allocation tr x order m pos i := by
  have old : Schedule tr x order m := fun b lt ↦ sched b (lt.trans_le early)
  exact Fin.ext ((allocation_at le sched pos early mem).trans
    (allocation_at (early.trans le) old pos le_rfl mem).symm)

theorem counter (le : n ≤ Q) (sched : Schedule tr x order n) (pos : 0 < Q)
    (early : q.val < n) (here : i ∈ order q) :
    (allocation tr x order n pos i).val =
      ((tr.base q.val).state.hist.inbox x).card + (order q).idxOf i := by
  have seq := sched q early
  have hit := List.mem_toFinset.mpr here
  rw [seq.listed,gap] at hit
  obtain ⟨new,old⟩ := Finset.mem_sdiff.mp hit
  obtain ⟨before,noDup⟩ := listed q.isLt.le
    (show Schedule tr x order q.val from fun b lt ↦ sched _ (lt.trans early))
  have miss : i ∉ posted order q.val := fun h ↦ old (before ▸ List.mem_toFinset.mpr h)
  rw [allocation_at le sched pos (show q.val+1 ≤ n from early) new,posted_step,
    List.idxOf_append_of_notMem miss,← before,List.toFinset_card_of_nodup noDup]

end BeeKEMVariants.Dynamic.D1Access
