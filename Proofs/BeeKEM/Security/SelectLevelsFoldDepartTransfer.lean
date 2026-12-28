module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartLoss

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

variable {via goal : P.PK}

theorem transfer_loss (honest : N.Honest K ops all) (bound : v ⊆ all) (use : Patch P → Prop)
    (vis :
  ∀ i ∈ v, Loss N v i → ∀ u m ds, N.msg i = .update u m ds → u ≠ x →
    (N.materialize (N.dag.past i)).key x = some p →
    use m →
    ∀ j ∈ v, j < i → Fixed u (N.msg j) → Changed N v i j → Affects N x i j →
      j ∈ N.dag.past i) :
  ∀ s ⊆ v, N.dag.Closed s → N.dag.Fork s →
    ∀ xs i ys, (N.dag.batch s).sort = xs ++ i :: ys →
    ∀ u m ds, N.msg i = .update u m ds →
    u ∉ addedUsers (N.payload s) →
    let t := Batch.pass (N.materialize (N.dag.prior s)) (xs.map N.msg)
    t.key u ≠ none → (N.materialize (N.dag.atEvent i)).key x = some p →
    use m →
    ∀ d, Together u x d (N.materialize (N.dag.past i)) →
      Shared (addedUsers (N.payload s)) u x d t := by
  intro s sub closed _ xs i ys eq u m ds sent old t live leaf last d near
  by_cases same : u = x
  · subst x
    exact (self_near live _).shared
  rw [Network.at_event,sent,Message.apply,Tree.key_install,ite_eq_right
    (fun h ↦ same h.1.symm)] at leaf
  obtain ⟨hi,_,before⟩ := sorted_prefix eq
  have notAdded : u ∉ addedUsers (xs.map N.msg) := by
    intro mem
    refine old (addedUsers_mono ?_ mem)
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact N.mem_payload.mpr ⟨j,((before j).mp hj).1,rfl⟩
  have change (j) (hj : j ∈ xs) : Fixed u (N.msg j) := by
    have inList := List.mem_map_of_mem (f := N.msg) hj
    exact ⟨fun add ↦ notAdded (mem_addedUsers.mpr ⟨_,inList,add⟩),
      fun rem ↦ live (pass_removed_absent _ (mem_removedUsers.mpr ⟨_,inList,rem⟩) notAdded)⟩
  refine duplicate_prefix honest (sub.trans bound) closed eq change ?_ live near
  intro j hj no
  obtain ⟨hb,lt⟩ := (before j).mp hj
  by_cases duplicate : Duplicate N (N.materialize (N.dag.prior s)) xs j
  · exact .inr duplicate
  left
  have visible (loss : Loss N v i) := vis i (sub (N.dag.batch_sub s hi)) loss u m ds sent same
    leaf last j (sub (N.dag.batch_sub s hb)) lt (change j hj)
  have lost (y) (rem : (N.msg j).Removes y) : Loss N v i :=
    ⟨s,sub,closed,hi,j,hb,lt,no,.inl ⟨y,rem⟩⟩
  refine ⟨fun rem ↦ no (visible (lost _ rem) (.inl ⟨_,rem⟩) (.inl rem)),?_⟩
  intro a _ ja seen newX
  have safe (loss : Loss N v i) : ¬ Changed N v i j := fun ch ↦
    no (visible loss ch (.inr ⟨a,of_decide_eq_true seen,ja,newX⟩))
  cases msg : N.msg j with
  | update => exact .inl (by rw [Network.isUpdate,msg])
  | remove y =>
    have rem : (N.msg j).Removes y := by rw [msg]; exact rfl
    exact (safe (lost _ rem) (.inl ⟨y,rem⟩)).elim
  | add y p =>
    have hit : (N.msg j).Adds y := by rw [msg]; exact rfl
    refine .inr ⟨y,p,msg,mem_addedUsers.mpr ⟨_,N.mem_payload.mpr ⟨j,hb,rfl⟩,hit⟩,?_⟩
    intro l hl jl rem
    obtain ⟨inB,li⟩ := (before l).mp hl
    exact safe (loss_add sub closed eq hj no duplicate hit hl jl rem)
      (.inr ⟨l,sub (N.dag.batch_sub s inB),jl,li,y,hit,rem⟩)

end Proofs.BeeKEM.Security.Proximity
