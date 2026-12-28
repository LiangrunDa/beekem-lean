module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceDevice

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}
variable (e : ℕ → Fin Q)

def location (n : ℕ) (x : Fin M) (i : ℕ) :=
  (roster (tr.base n).state.hist (inbox tr n x)).image fun j ↦
    (e j, (D1Reset.OnTrace.history tr x n i).pos j)

theorem location_count (le : n ≤ Q) (x : Fin M) (i : ℕ) :
    (location tr e n x i).card ≤ (arrived tr n x).card := by
  rw [arrived_card tr le]
  exact Finset.card_image_le.trans (Finset.card_le_card (roster_sub _ _))

variable {orders : Fin M → Fin Q → List ℕ}

theorem source_table (le : n ≤ Q) (sched : D1Access.Schedules tr orders n) (pos : 0 < Q)
    (issued : i ∈ (tr.base n).state.hist.seen)
    (src : inbox tr n x = (tr.base n).state.hist.dag.atEvent i) :
    let slot := D1Access.positions tr orders n pos x
    let old := D1Reset.OnTrace.history tr x n i
    (∀ y, (board tr orders n pos x).current y = (old.addr y).map (fun j ↦ (slot j).val)) ∧
    (∀ j ∈ (tr.base n).state.hist.seen, ∀ v,
      (slot j,some v) ∈ location tr slot n x i ↔ old.pos j = some v) ∧
    (location tr slot n x i).card = old.size := by
  obtain ⟨b,coh⟩ := D1Reset.OnTrace.invariant tr x n le i issued
  let g := (tr.base n).state.hist
  let slot := D1Access.positions tr orders n pos x
  have distinct : Address.Distinct slot g.seen := D1Access.distinct le (sched x) pos
  have localID {j : ℕ} (mem : j ∈ roster g (inbox tr n x)) : j ∈ g.seen :=
    g.sub _ (roster_sub _ _ mem)
  refine ⟨?_,?_,?_⟩
  · intro y
    rw [coh.table,← src]
    exact D1Access.current_slot tr le sched pos x y
  · intro j hj v
    constructor
    · intro hit
      obtain ⟨z,hz,same⟩ := Finset.mem_image.mp hit
      obtain ⟨eq,found⟩ := Prod.mk.inj same
      have jEq := distinct z (localID hz) j hj eq
      exact jEq ▸ found
    intro found
    obtain ⟨hv,leaf⟩ := (coh.index j v).mp found
    have active := coh.fit.mem_of_leaf hv leaf
    rw [← src] at active
    exact Finset.mem_image.mpr ⟨j,active,Prod.ext rfl found⟩
  rw [coh.size,←coh.fit.count,←src,location]
  apply Finset.card_image_of_injOn
  intro u hu v hv eq
  exact distinct u (localID hu) v (localID hv) (Prod.mk.inj eq).1

end BeeKEMVariants.Dynamic.Space

end
