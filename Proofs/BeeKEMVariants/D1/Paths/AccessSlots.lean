module

public import Proofs.BeeKEMVariants.D1.Paths.AccessDirectory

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
variable {order : Fin Q → List ℕ}

def posted (order : Fin Q → List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if h : n < Q then posted order n ++ order ⟨n,h⟩ else posted order n

theorem posted_step (order : Fin Q → List ℕ) (q : Fin Q) :
    posted order (q.val+1) = posted order q.val ++ order q := by
  rw [posted,dite_eq_left q.isLt]

theorem listed (le : n ≤ Q) (sched : Schedule tr x order n) :
    (posted order n).toFinset = (tr.base n).state.hist.inbox x ∧ (posted order n).Nodup := by
  induction n with
  | zero => rw [posted,Trace.base,tr.start]; exact ⟨rfl,List.nodup_nil⟩
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    obtain ⟨prev,nd⟩ := ih b.isLt.le (fun q lt ↦ sched q (lt.trans n.lt_succ_self))
    have topo := sched b n.lt_succ_self
    rw [show n+1 = b.val+1 from rfl,posted_step]
    constructor
    · rw [List.toFinset_append,prev,topo.listed,gap,Finset.union_sdiff_of_subset
        ((tr.later n.le_succ le).hist.inbox x)]
    refine List.nodup_append.mpr ⟨nd,topo.nodup,?_⟩
    intro j old v new same
    subst v
    have a := List.mem_toFinset.mpr old
    have c := List.mem_toFinset.mpr new
    rw [prev] at a
    rw [topo.listed] at c
    exact (Finset.mem_sdiff.mp c).2 a

def complete (tr : Trace Q M α β γ A) (x : Fin M) (order : Fin Q → List ℕ) (n : ℕ) :=
  let g := (tr.base n).state.hist
  posted order n ++ (g.seen \ g.inbox x).sort (· ≤ ·)

theorem complete_spec (le : n ≤ Q) (sched : Schedule tr x order n) :
    let xs := complete tr x order n
    xs.toFinset = (tr.base n).state.hist.seen ∧ xs.length ≤ Q := by
  obtain ⟨prev,nd⟩ := listed le sched
  let g := (tr.base n).state.hist
  have eq : (complete tr x order n).toFinset = g.seen := by
    rw [complete,List.toFinset_append,prev,Finset.sort_toFinset,
      Finset.union_sdiff_of_subset (g.sub x)]
  have unique : (complete tr x order n).Nodup := by
    refine List.nodup_append.mpr ⟨nd,Finset.sort_nodup _ _,?_⟩
    intro j old v new same
    subst v
    have a := List.mem_toFinset.mpr old
    rw [prev] at a
    exact (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp new)).2 a
  exact ⟨eq,(List.toFinset_card_of_nodup unique).symm.trans_le
    ((congrArg Finset.card eq).trans_le (seen_bound (tr := tr) le))⟩

def allocation (tr : Trace Q M α β γ A) (x : Fin M) (order : Fin Q → List ℕ)
    (n : ℕ) (pos : 0 < Q) (j : ℕ) : Fin Q :=
  let u := (complete tr x order n).idxOf j
  if h : j ≠ 0 ∧ u < Q then ⟨u,h.2⟩ else ⟨0,pos⟩

theorem allocation_zero (tr : Trace Q M α β γ A) (x : Fin M)
    (order : Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) :
    (allocation tr x order n pos 0).val = 0 := by simp [allocation]

theorem allocated (le : n ≤ Q) (sched : Schedule tr x order n)
    (pos : 0 < Q) (mem : i ∈ (tr.base n).state.hist.seen) :
    (allocation tr x order n pos i).val = (complete tr x order n).idxOf i := by
  obtain ⟨eq,width⟩ := complete_spec le sched
  have hit := List.mem_toFinset.mp (eq.symm ▸ mem : i ∈ (complete tr x order n).toFinset)
  have nz := (tr.base n).state.hist.positive i mem
  have limit := (List.idxOf_lt_length_of_mem hit).trans_le width
  simp [allocation,nz.ne',limit]

theorem distinct (le : n ≤ Q) (sched : Schedule tr x order n) (pos : 0 < Q) :
    Address.Distinct (allocation tr x order n pos) (tr.base n).state.hist.seen := by
  intro i hi j hj eq
  have he := congrArg Fin.val eq
  rw [allocated le sched pos hi,allocated le sched pos hj] at he
  have list := (complete_spec le sched).1
  have inside := List.mem_toFinset.mp (list.symm ▸ hi : i ∈ (complete tr x order n).toFinset)
  exact (List.idxOf_inj inside).mp he

end BeeKEMVariants.Dynamic.D1Access
