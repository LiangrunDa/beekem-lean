module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

def select (pos : 0 < Q) (i : ℕ) : Fin Q := if h : i < Q then ⟨i,h⟩ else ⟨0,pos⟩

def reserve (pos : 0 < Q) : ℕ → List (Named M α γ) → List (Label M × Fin Q)
  | _,[] => []
  | n,msg::tail => (msg.label,select pos n)::reserve pos (n+1) tail

theorem places (pos : 0 < Q) (msg : ℕ → Named M α γ) (xs : List ℕ)
    (distinct : xs.Nodup) (n : ℕ)
    (atIndex : ∀ i ∈ xs, (e i).val = n + xs.idxOf i) :
    reserve pos n (xs.map msg) = xs.map (fun i ↦ ((msg i).label,e i)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    have eq := atIndex i List.mem_cons_self
    rw [List.idxOf_cons_self,Nat.add_zero] at eq
    have id : select pos n = e i := by
      rw [← eq,select,dite_eq_left (e i).isLt]
    rw [List.map_cons,List.map_cons,reserve,id]
    apply congrArg (List.cons _)
    apply ih unique
    intro j inside
    have ne : i ≠ j := by rintro rfl; contradiction
    have value := atIndex j (List.mem_cons_of_mem _ inside)
    simp only [List.idxOf_cons,beq_iff_eq,ite_eq_right ne] at value
    omega

noncomputable section

def rows (tr : Stage.Trace Q M α β γ A) (q : Fin Q) (xs : List ℕ) :=
  xs.map (fun i ↦ named tr (q.val+1) i q)

theorem places_eq (sched : Schedule tr x order (q.val+1)) :
    let e := allocation tr x order (q.val+1) q.pos
    reserve q.pos ((tr.base q.val).state.hist.inbox x).card (rows tr q (order q)) =
      (order q).map (entryAt tr e (q.val+1)) :=
  places q.pos (fun i ↦ named tr (q.val+1) i q) (order q)
    (sched q q.val.lt_succ_self).nodup _
    (fun _ hi ↦ counter (q := q) q.isLt sched q.pos q.val.lt_succ_self hi)

theorem grew (sched : Schedule tr x order (q.val+1)) :
    ((tr.base q.val).state.hist.inbox x).card + (rows tr q (order q)).length =
      ((tr.base (q.val+1)).state.hist.inbox x).card := by
  have prior : Schedule tr x order q.val := fun j h ↦ sched _ (h.trans q.val.lt_succ_self)
  obtain ⟨before,nd⟩ := listed q.isLt.le prior
  obtain ⟨after,nd'⟩ := listed q.isLt sched
  rw [rows,List.length_map,← before,← after,List.toFinset_card_of_nodup nd,
    List.toFinset_card_of_nodup nd',posted_step,List.length_append]

end
end BeeKEMVariants.Dynamic.D1ReadWire
