module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceSharing

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

def fragments (n : ℕ) (s : View) := ∑ i ∈ s, (Recover.messages tr n i).length

theorem fragments_eq (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen) :
    fragments tr n s =
      (∑ i ∈ s, ((tr.base n).book i).dirty.card) +
      ∑ i ∈ s, 2 * ((tr.base n).state.hist.event i).row.isSome.toNat := by
  rw [fragments,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨b,o⟩ := D1Access.origin le (sub hi)
  rw [o.raw,D1Wire.patch_length tr o.pub,D1Wire.live_eq tr o.pub,at_birth tr o]

def encoded (n : ℕ) (s : View) (p : D1Wire.Code P) (b : D1Wire.Code W) :=
  ∑ i ∈ s, (D1Wire.write p b (Recover.messages tr n i)).length

theorem encoded_eq (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    {p : D1Wire.Code P} {b : D1Wire.Code W}
    (valid : ∀ q, D1Wire.Valid p b (D1Wire.data tr q)) :
    encoded tr n s p b =
      ∑ i ∈ s, D1Wire.payload p.width b.width ((tr.base n).book i).dirty.card
        ((tr.base n).state.hist.event i).row.isSome := by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨q,o⟩ := D1Access.origin le (sub hi)
  rw [o.raw,D1Wire.patch_eq tr o.pub,D1Wire.write_length (valid q),
    D1Wire.live_eq tr o.pub,at_birth tr o]

noncomputable def fee (g : Variants.C1.History (Fin M)) (u i : ℕ) : ℕ := by
  classical
  exact if g.dag.Fork (g.dag.past i) then u - 1 else
    if (g.event i).row.isSome then Nat.clog 2 u else 2*Nat.clog 2 (u+1)

theorem dirty_fee (le : n ≤ Q) (seen : i ∈ (tr.base n).state.hist.seen) :
    ((tr.base n).book i).dirty.card ≤ fee (tr.base n).state.hist ((tr.base n).book i).n i := by
  classical
  obtain ⟨q,o⟩ := D1Access.origin le seen
  have ext := (Home.progress tr o.earlier.le le).hist
  rw [← tr.old] at ext
  have equiv : (tr.base n).state.hist.dag.Fork
      ((tr.idx q).state.hist.inbox ((tr.base n).state.hist.event i).author) ↔
      D1Wire.forked tr q ((tr.base n).state.hist.event i) := by
    unfold D1Wire.forked DAG.Fork
    apply and_congr_right
    intro _
    apply forall_congr'
    intro u
    apply forall_congr'
    intro mem
    rw [ext.atEvent ((tr.idx q).state.hist.sub _ mem)]
  rw [at_birth tr o,fee,o.past,propext equiv]
  split
  · rename_i fk
    exact (D1Wire.fork_dirty tr o.pub fk).le
  rename_i one
  obtain ⟨cap,row⟩ := D1Wire.sequential_dirty tr o.pub one
  split
  · exact row (by assumption)
  exact cap

end BeeKEMVariants.Dynamic.Space
