module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseRaw
public import Proofs.BeeKEMVariants.D1.Wire.WireBounds

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage

variable {P S W A : Type} {Q M i j n : ℕ} {q : Fin Q}
  {a : Variants.C1.Event (Fin M)} {c : Cache Q M P W}

theorem stores_append (M : ℕ) (xs ys : Patch P W) :
    stores M (xs++ys) = stores M xs + stores M ys := by
  induction xs with
  | nil => simp [stores]
  | cons e xs ih =>
    obtain ⟨o,v⟩ := e
    simp only [List.cons_append,stores,ih,Nat.add_assoc]

theorem stores_rows (M : ℕ) (d : D1Wire.Content P W) (ks : List ℕ)
    (ok : ∀ k ∈ ks, 0 < k ∧ k < M) : stores M (ks.map (d.row M)) = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have bounds := ok k List.mem_cons_self
    have e := ih (fun l hl ↦ ok l (List.mem_cons_of_mem _ hl))
    rw [List.map_cons,List.length_cons]
    change stores M ((M-k,_) :: _) = _
    rw [stores,ite_eq_left (by omega),e,Nat.add_comm]

noncomputable section
variable (tr : Trace Q M P S W A)

theorem new_rows (pub : tr.Posted q a) :
    stores M (tr.patch q) =
      (tr.frame q).dirty.card + ((tr.idx q).live (tr.cmd q)).toNat := by
  let d := D1Wire.data tr q
  have bounds (k : ℕ) (mem : k ∈ (tr.frame q).dirty.sort (· ≤ ·)) : 0 < k ∧ k < M := by
    have h := (D1Wire.frame_cost tr pub).1 ((Finset.mem_sort _).mp mem)
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h
    exact ⟨lo,hi.trans_le (tr.room pub)⟩
  rw [D1Wire.patch_eq tr pub,D1Wire.Content.patch,stores_append,stores_append,
    stores_rows M d _ bounds,Finset.length_sort]
  have zero : 0 ≠ M := tr.hm.ne
  cases (tr.idx q).live (tr.cmd q) <;> simp [stores,zero,Nat.add_comm]

def installed (c : Cache Q M P W) (n i : ℕ) (q : Fin Q) :=
  store c i q (Recover.messages tr n i)

structure Registered (c : Cache Q M P W) (n i : ℕ) (q : Fin Q) : Prop where
  earlier : q.val < n
  birth : lookup tr.flags i = some q
  published : tr.Posted q ((tr.base n).state.hist.event i)
  message : Recover.messages tr n i = tr.patch q
  version : (tr.base n).book i = tr.frame q
  ready : Covers (installed tr c n i q) tr.flags (Recover.messages tr n)
    ((tr.base n).state.hist.dag.atEvent i)
  examined : (Recover.messages tr n i).length = ((tr.base n).book i).dirty.card + 2
  written : stores M (Recover.messages tr n i) = ((tr.base n).book i).dirty.card + 1
  ordinary : ¬ D1Wire.forked tr q ((tr.base n).state.hist.event i) →
    ((tr.base n).book i).dirty.card ≤ Nat.clog 2 ((tr.base n).book i).n
  merged : D1Wire.forked tr q ((tr.base n).state.hist.event i) →
    ((tr.base n).book i).dirty.card = ((tr.base n).book i).n-1

theorem register (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (found : lookup (tr.base n).sent i = some q)
    (old : Covers c tr.flags (Recover.messages tr n) ((tr.base n).state.hist.dag.past i)) :
    Registered tr c n i q := by
  obtain ⟨b,_,issued,renameAt⟩ := (tr.sound n le).old mem
  have hq : b = q := Option.some.inj (renameAt.symm.trans found)
  subst b
  obtain ⟨b,lt,pub,rank,book,patch,_⟩ := Recover.from_history tr q n le i mem
  have born := tr.birth pub
  rw [rank] at born
  have hq : b = q := Option.some.inj (born.symm.trans issued)
  subst b
  have live := Stage.Index.live_iff.mpr ⟨_,pub,row⟩
  refine ⟨lt,issued,pub,patch,book,old.add issued,?_,?_,?_,?_⟩
  · rw [patch,book,D1Wire.patch_length tr pub,live]
    rfl
  · rw [patch,book,new_rows tr pub,live]
    rfl
  · intro one
    rw [book]
    exact (D1Wire.sequential_dirty tr pub one).2 row
  intro multi
  rw [book]
  exact D1Wire.fork_dirty tr pub multi

end
end BeeKEMVariants.Dynamic.D1Traverse
