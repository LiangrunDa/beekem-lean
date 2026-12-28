module

public import Proofs.BeeKEMVariants.D1.Machine.PoolCopy

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

variable {U V R : Type} [DecidableEq U] {p : Op U V R}
    {s t : State U V} {a : R} {r w : ℕ}

theorem Runs.range (tr : Runs p s t a r w) :
    s.h.cap ≤ t.h.cap ∧ t.h.cap ≤ s.h.cap + w ∧
      ∀ i, t.h.cap ≤ i → t.node i = s.node i := by
  induction tr with
  | done => exact ⟨le_rfl,Nat.le_add_right _ _,fun _ _ ↦ rfl⟩
  | reg _ ih | ref _ ih | fetch _ _ ih => exact ih
  | header mon limit _ ih =>
    refine ⟨mon.trans ih.1,?_,ih.2.2⟩
    have hi := ih.2.1
    dsimp only at hi
    omega
  | bindAt _ ih =>
    exact ⟨ih.1,ih.2.1.trans (Nat.le_succ _),ih.2.2⟩
  | @store s t a r w i c p inside rest ih =>
    refine ⟨ih.1,ih.2.1.trans (Nat.le_succ _),?_⟩
    intro j hj
    have hi : i < t.h.cap := inside.trans_le ih.1
    exact (ih.2.2 j hj).trans (Function.update_of_ne (show j ≠ i by omega) ..)
  | seq _ _ first last =>
    refine ⟨first.1.trans last.1,?_,?_⟩
    · exact last.2.1.trans ((Nat.add_le_add_right first.2.1 _).trans (Nat.add_assoc ..).le)
    · exact fun i hi ↦ (last.2.2 i hi).trans (first.2.2 i (last.1.trans hi))

theorem Runs.touched (tr : Runs p s t a r w) :
    ∃ xs : List U, xs.length ≤ w ∧ ∀ x ∉ xs, t.refs x = s.refs x := by
  induction tr with
  | done => exact ⟨[],Nat.zero_le _,fun _ _ ↦ rfl⟩
  | reg _ ih | ref _ ih | fetch _ _ ih => exact ih
  | header _ _ _ ih | store _ _ ih =>
    obtain ⟨xs,le,eq⟩ := ih
    exact ⟨xs,Nat.le_succ_of_le le,eq⟩
  | @bindAt s t a r w x e p rest ih =>
    obtain ⟨xs,le,eq⟩ := ih
    refine ⟨x::xs,Nat.succ_le_succ le,?_⟩
    intro y hy
    have ne : y ≠ x := fun h ↦ hy (List.mem_cons.mpr (Or.inl h))
    exact (eq y (fun h ↦ hy (List.mem_cons_of_mem _ h))).trans (Function.update_of_ne ne ..)
  | seq _ _ first last =>
    obtain ⟨xs,hx,eq⟩ := first
    obtain ⟨ys,hy,ey⟩ := last
    refine ⟨xs++ys,by rw [List.length_append]; exact Nat.add_le_add hx hy,?_⟩
    intro u hu
    exact (ey _ (fun h ↦ hu (List.mem_append_right _ h))).trans
      (eq _ (fun h ↦ hu (List.mem_append_left _ h)))

end BeeKEMVariants.Dynamic.D1Pool
