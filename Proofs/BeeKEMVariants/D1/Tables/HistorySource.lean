module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

variable {P : Type}

inductive Cell (P : Type) where
  | absent
  | reserved
  | held (p : P)

structure Source (V P : Type) where
  here : V → Cell P
  get : V → Option P

def Source.load (D : Source V P) (v : V) : Option P :=
  match D.here v with
  | .held p => some p
  | _ => D.get v

def Source.need (D : Source V P) (v : V) : Bool :=
  match D.here v with
  | .held _ => false
  | _ => true

def Source.allocate (D : Source V P) (v : V) : Bool :=
  match D.here v with
  | .absent => true
  | _ => false

def Source.refs (D : Source V P) (direct : P → List V) (v : V) :=
  (D.load v).elim [] direct

structure Result (V : Type) where
  done : V → Bool
  order : List V
  first : List V
  transfer : List V
  reserve : List V
  probes : Nat

def pull [DecidableEq V] (D : Source V P) (direct : P → List V)
    (wf : WellFounded (fun u v ↦ u ∈ D.refs direct v)) (done : V → Bool) (root : V) : Result V :=
  let z := visit ⟨D.refs direct,wf⟩ ⟨root⟩ ⟨done,0,[],[]⟩
  let first := z.entered.reverse
  ⟨z.done,z.closed.reverse,first,first.filter D.need,first.filter D.allocate,z.visits⟩

variable [DecidableEq V] {D : Source V P} {direct : P → List V}
    {G : Graph V} {done : V → Bool} {root : V} {z : Result V}

structure Exact (D : Source V P) (G : Graph V) (done : V → Bool) (root : V) (z : Result V) :
    Prop where
  schedule : Adds G done z.order z.done
  obtained : z.done root = true
  scope : ∀ v ∈ z.order, Under G v root
  once : z.first.Perm z.order
  transfer : z.transfer = z.first.filter D.need
  reserved : z.reserve = z.first.filter D.allocate
  probes : z.probes = 1 + edges G z.order
  origin : ∀ v ∈ z.order, v = root ∨ ∃ p ∈ z.order, v ∈ G.refs p

theorem pull_exact (D : Source V P) (direct : P → List V)
    (wf : WellFounded (fun u v ↦ u ∈ D.refs direct v)) (done : V → Bool) (root : V) :
    Exact D ⟨D.refs direct,wf⟩ done root (pull D direct wf done root) := by
  let G : Graph V := ⟨D.refs direct,wf⟩
  obtain ⟨xs, tr⟩ := visit_trace G root ⟨done,0,[],[]⟩
  have rev : (visit G ⟨root⟩ ⟨done,0,[],[]⟩).closed.reverse = xs := by
    simp [tr.closed]
  have perm : (visit G ⟨root⟩ ⟨done,0,[],[]⟩).entered.reverse.Perm xs := by
    simpa only [List.append_nil] using (List.reverse_perm _).trans tr.first
  dsimp only [pull]
  change Exact D G done root ⟨_,_,_,_,_,_⟩
  rw [show (visit ⟨D.refs direct,wf⟩ ⟨root⟩ ⟨done,0,[],[]⟩).closed.reverse = xs from rev]
  refine ⟨tr.adds,tr.ready _ List.mem_cons_self,?_,perm,rfl,rfl,tr.visits,by simpa only [List.mem_singleton] using tr.origin⟩
  intro v hv
  obtain ⟨p,hp,path⟩ := tr.within _ hv
  obtain rfl := List.mem_singleton.mp hp
  exact path

theorem Exact.nodup (h : Exact D G done root z) :
    z.order.Nodup ∧ z.first.Nodup ∧ z.transfer.Nodup ∧ z.reserve.Nodup := by
  have once := h.once.nodup_iff.mpr h.schedule.nodup
  rw [h.transfer,h.reserved]
  exact ⟨h.schedule.nodup,once,once.filter _,once.filter _⟩

theorem Exact.transfer_iff (h : Exact D G done root z) (v : V) :
    v ∈ z.transfer ↔ v ∈ z.order ∧ D.need v = true := by
  rw [h.transfer,List.mem_filter,h.once.mem_iff]

theorem Exact.reserve_iff (h : Exact D G done root z) (v : V) :
    v ∈ z.reserve ↔ v ∈ z.order ∧ D.here v = .absent := by
  rw [h.reserved,List.mem_filter,h.once.mem_iff]
  cases eq : D.here v <;> simp [Source.allocate,eq]

theorem Exact.visits (h : Exact D G done root z) :
    z.order.length ≤ z.probes ∧ z.reserve.length ≤ z.transfer.length ∧
      z.transfer.length ≤ z.order.length := by
  have less : z.reserve ⊆ z.transfer := by
    intro v hv
    obtain ⟨mem,first⟩ := (h.reserve_iff v).mp hv
    exact (h.transfer_iff v).mpr ⟨mem,by simp [Source.need,first]⟩
  refine ⟨?_,List.Subperm.length_le (List.subperm_of_subset h.nodup.2.2.2 less),?_⟩
  · have sub : z.order ⊆ root :: z.order.flatMap G.refs := by
      intro v hv
      rw [List.mem_cons,List.mem_flatMap]
      exact h.origin v hv
    have n := List.Subperm.length_le (List.subperm_of_subset h.nodup.1 sub)
    rw [h.probes,Nat.add_comm]
    simpa only [List.length_cons,List.length_flatMap,edges] using n
  rw [h.transfer,← h.once.length_eq]
  exact List.length_filter_le _ _

end BeeKEMVariants.Dynamic.HistoryPull
