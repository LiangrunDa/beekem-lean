module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryReach

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

variable {P : Type} {D : Source V P} {G : Graph V} {old : V → Bool}
    {root : V} {z : Result V}

def queries (G : Graph V) (root : V) (z : Result V) := root :: z.order.flatMap G.refs

def prior (G : Graph V) (old : V → Bool) (root : V) (z : Result V) :=
  ((queries G root z).filter old).length

def again (G : Graph V) (old : V → Bool) (root : V) (z : Result V) :=
  ((queries G root z).filter (fun v ↦ !(old v))).length - z.order.length

def pending (D : Source V P) (v : V) : Bool :=
  match D.here v with
  | .reserved => true
  | _ => false

def filled (D : Source V P) (v : V) : Bool := !(D.need v)

def volume (cost : V → Nat) (xs : List V) := (xs.map cost).sum

variable [DecidableEq V]

omit [DecidableEq V] in
theorem split_length (f : V → Bool) (xs : List V) :
    (xs.filter f).length + (xs.filter (fun v ↦ !(f v))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    cases e : f v <;> simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_true,Bool.not_false,List.length_cons] <;> omega

theorem Exact.calls (h : Exact D G old root z) :
    z.probes = (queries G root z).length ∧
      z.probes = prior G old root z + again G old root z + z.order.length := by
  have sub : z.order ⊆ (queries G root z).filter (fun v ↦ !(old v)) := by
    intro v hv
    rw [List.mem_filter,queries,List.mem_cons,List.mem_flatMap]
    exact ⟨h.origin _ hv,by simp [h.schedule.fresh hv]⟩
  have le := List.Subperm.length_le (List.subperm_of_subset h.nodup.1 sub)
  have eq : z.probes = (queries G root z).length := by
    simp only [queries,List.length_cons,List.length_flatMap,edges,h.probes,Nat.add_comm]
  refine ⟨eq,?_⟩
  have split := split_length old (queries G root z)
  unfold prior again
  omega

theorem Exact.wire (h : Exact D G old root z) (cost : V → Nat) :
    volume cost z.transfer = volume cost (z.order.filter D.need) ∧
      volume cost z.reserve = volume cost (z.order.filter D.allocate) := by
  rw [h.transfer,h.reserved]
  exact ⟨((h.once.filter D.need).map cost).sum_eq,((h.once.filter D.allocate).map cost).sum_eq⟩

theorem Exact.classify (h : Exact D G old root z) (v : V) :
    (v ∈ z.reserve ↔ Reach G old root v ∧ D.here v = .absent) ∧
    (v ∈ z.transfer ∧ v ∉ z.reserve ↔ Reach G old root v ∧ D.here v = .reserved) ∧
    (v ∈ z.order ∧ v ∉ z.transfer ↔ Reach G old root v ∧ ∃ p, D.here v = .held p) := by
  rw [h.reserve_iff,h.transfer_iff,h.reach]
  cases eq : D.here v <;> simp [Source.need,eq]

omit [DecidableEq V] in
theorem sum_classes (D : Source V P) (xs : List V) :
    (xs.filter D.need).length = (xs.filter D.allocate).length + (xs.filter (pending D)).length ∧
    xs.length = (xs.filter D.need).length + (xs.filter (filled D)).length := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    cases e : D.here v <;>
      simp only [List.filter_cons,Source.need,Source.allocate,pending,filled,e,
        Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false,List.length_cons] <;>
      omega

theorem Exact.cells (h : Exact D G old root z) :
    z.transfer.length = z.reserve.length + (z.order.filter (pending D)).length ∧
      z.order.length = z.transfer.length + (z.order.filter (filled D)).length := by
  rw [h.transfer,h.reserved,(h.once.filter _).length_eq,(h.once.filter _).length_eq]
  exact sum_classes D _

end BeeKEMVariants.Dynamic.HistoryPull
