module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanCarry

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

variable {j a c e f k : Nat} {M : Finset U} {keep : Nat → Bool} {S : Finset U}

def PresentBefore (N : Network U P) (t : Tree U P) (xs : List Nat) (j : Nat) (y : U) : Prop :=
  (t.Member y ∧ ∀ k ∈ xs, k < j → ¬ (N.msg k).Removes y) ∨
  ∃ a ∈ xs, a < j ∧ (N.msg a).Adds y ∧ ∀ k ∈ xs, a < k → k < j → ¬ (N.msg k).Removes y

theorem PresentBefore.tail (seen : PresentBefore N t (i :: xs) j y)
    (earlier : i < j) (lt : ∀ k ∈ xs, i < k) :
    PresentBefore N (Batch.applyOne t (N.msg i)) xs j y := by
  rcases seen with ⟨base,stay⟩|⟨a,ha,aj,add,stay⟩
  · refine .inl ⟨(Batch.one_member ..).mpr ⟨.inl base,stay _ List.mem_cons_self earlier⟩,?_⟩
    exact fun k hk ↦ stay k (List.mem_cons_of_mem _ hk)
  rcases List.mem_cons.mp ha with eq|mem
  · subst a
    have alive : ¬ (N.msg i).Removes y := by
      cases eq : N.msg i <;> simp [eq,Message.Adds,Message.Removes] at add ⊢
    refine .inl ⟨(Batch.one_member ..).mpr ⟨.inr add,alive⟩,?_⟩
    exact fun k hk ↦ stay k (List.mem_cons_of_mem _ hk) (lt _ hk)
  exact .inr ⟨a,mem,aj,add,fun k hk ↦ stay k (List.mem_cons_of_mem _ hk)⟩

def Duplicate (N : Network U P) (t : Tree U P) (xs : List Nat) (j : Nat) : Prop :=
  ∃ y, (N.msg j).Adds y ∧ PresentBefore N t xs j y

theorem Duplicate.tail (dup : Duplicate N t (i :: xs) j)
    (earlier : i < j) (lt : ∀ k ∈ xs, i < k) :
    Duplicate N (Batch.applyOne t (N.msg i)) xs j := by
  obtain ⟨y,add,seen⟩ := dup
  exact ⟨y,add,seen.tail earlier lt⟩

theorem Duplicate.stays (dup : Duplicate N t xs j) (x : U) : ¬ (N.msg j).Removes x := by
  obtain ⟨y,add,_⟩ := dup
  cases eq : N.msg j <;> simp [eq,Message.Adds,Message.Removes] at add ⊢

theorem Duplicate.no_effect (dup : Duplicate N t (j :: xs) j) (lt : ∀ k ∈ xs, j < k) :
    Batch.applyOne t (N.msg j) = t := by
  obtain ⟨y,add,⟨base,_⟩|⟨a,ha,aj,_⟩⟩ := dup
  · have live := Option.ne_none_iff_exists'.mpr base
    cases eq : N.msg j <;> simp [eq,Message.Adds] at add
    subst y
    rw [Batch.applyOne,ite_eq_right live]
  rcases List.mem_cons.mp ha with eq|mem
  · exact (aj.ne eq).elim
  exact (aj.asymm (lt _ mem)).elim

end Proofs.BeeKEM.Security.Proximity
