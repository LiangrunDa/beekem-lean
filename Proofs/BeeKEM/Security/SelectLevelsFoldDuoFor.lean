module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoAccount

@[expose] public section

namespace Proofs.BeeKEM.Security.Proximity

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P}
    {all s : View} {b t l r : Tree U P} {u x y : U} {d n : Nat}
    {m : Patch P} {ds : List P.PK} {p : P.PK}

variable {K : Keys P} {ops : Nat → Action U P} {v : View}
    {i : Nat} {xs ys : List Nat}

structure Authored (N : Network U P) (ops : Nat → Action U P) (all : View) : Prop where
  order : ∀ i ∈ all, ∀ j ∈ all, i < j →
    (ops i).author = (ops j).author → i ∈ N.dag.past j
  other : ∀ i ∈ all, ¬ (ops i).Removes (ops i).author

def Two (U : Type) : Prop := ∀ a b c : U, a ≠ c → b ≠ c → a = b

def Changed (N : Network U P) (s : View) (i j : Nat) : Prop :=
  (∃ y, (N.msg j).Removes y) ∨
    ∃ k ∈ s, j < k ∧ k < i ∧ ∃ y, (N.msg j).Adds y ∧ (N.msg k).Removes y

variable {j : Nat}

omit [DecidableEq U] in
theorem Changed.mono (h : Changed N s i j) (inc : s ⊆ v) : Changed N v i j := by
  rcases h with gone|⟨l,hl,w⟩
  · exact .inl gone
  exact .inr ⟨l,inc hl,w⟩

omit [DecidableEq U] in
theorem Changed.structural (h : Changed N s i j) : N.isUpdate j = false := by
  rcases h with ⟨_,gone⟩|⟨_,_,_,_,_,add,_⟩
  · cases he : N.msg j <;> simp [he,Message.Removes,Network.isUpdate] at gone ⊢
  · cases he : N.msg j <;> simp [he,Message.Adds,Network.isUpdate] at add ⊢

def SeesChanges (N : Network U P) (s : View) : Prop :=
  ∀ i ∈ s, ∀ u m ds, N.msg i = .update u m ds →
    ∀ j ∈ s, j < i → Fixed u (N.msg j) → Changed N s i j → j ∈ N.dag.past i

omit [DecidableEq U] in
theorem SeesChanges.subset (h : SeesChanges N all) (sub : s ⊆ all) : SeesChanges N s :=
  fun i hi u m ds row j hj lt fx ch ↦ h i (sub hi) u m ds row j (sub hj) lt fx (ch.mono sub)

def Affects (N : Network U P) (x : U) (i j : Nat) : Prop :=
  (N.msg j).Removes x ∨ ∃ a ∈ N.dag.past i, j < a ∧ (N.msg a).Adds x

def SeesFor (N : Network U P) (x : U) (s : View) : Prop :=
  ∀ i ∈ s, ∀ u m ds, N.msg i = .update u m ds → u ≠ x →
    (N.materialize (N.dag.past i)).Member x →
    ∀ j ∈ s, j < i → Fixed u (N.msg j) → Changed N s i j → Affects N x i j →
      j ∈ N.dag.past i

theorem SeesChanges.for_user (h : SeesChanges N s) (x : U) : SeesFor N x s :=
  fun i hi u m ds row _ _ j hj lt fx ch _ ↦ h i hi u m ds row j hj lt fx ch

theorem SeesFor.subset (h : SeesFor N x all) (sub : s ⊆ all) : SeesFor N x s :=
  fun i hi u m ds row ne live j hj lt fx ch aff ↦
    h i (sub hi) u m ds row ne live j (sub hj) lt fx (ch.mono sub) aff

theorem self_near (live : t.key u ≠ none) (d : Nat) : Together u u d t := by
  induction t with
  | node a b w ia ib =>
    by_cases left : a.key u = none
    · exact .inr (.inr (ib (by simpa [Tree.key,left] using live)))
    exact .inr (.inl (ia left))
  | leaf => exact Together.of_depth live live (Nat.zero_le _)
  | empty | tomb => exact (live rfl).elim

theorem SeesFor.carries (vis : SeesFor N x v) (honest : N.Honest K ops all)
    (bound : v ⊆ all) : Carries N x v := by
  intro s sub closed _ xs i ys eq u m ds sent old t live d near
  by_cases same : u = x
  · subst x
    exact (self_near live _).shared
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
  refine to_prefix honest (sub.trans bound) closed eq change ?_ live near
  intro j hj no
  obtain ⟨hb,lt⟩ := (before j).mp hj
  have visible := vis i (sub (N.dag.batch_sub s hi)) u m ds sent same
    (Option.ne_none_iff_exists'.mp near.live.2) j (sub (N.dag.batch_sub s hb)) lt (change j hj)
  refine ⟨fun rem ↦ no (visible (.inl ⟨_,rem⟩) (.inl rem)),?_⟩
  intro a _ ja seen newX
  have safe : ¬ Changed N v i j := fun ch ↦
    no (visible ch (.inr ⟨a,of_decide_eq_true seen,ja,newX⟩))
  cases msg : N.msg j with
  | update => exact .inl (by rw [Network.isUpdate,msg])
  | remove y => exact (safe (.inl ⟨y,by rw [msg]; exact rfl⟩)).elim
  | add y p =>
    have hit : (N.msg j).Adds y := by rw [msg]; exact rfl
    refine .inr ⟨y,p,msg,mem_addedUsers.mpr ⟨_,N.mem_payload.mpr ⟨j,hb,rfl⟩,hit⟩,?_⟩
    intro l hl jl rem
    obtain ⟨inB,li⟩ := (before l).mp hl
    exact safe (.inr ⟨l,sub (N.dag.batch_sub s inB),jl,li,y,hit,rem⟩)

theorem SeesFor.current (vis : SeesFor N x (N.dag.atEvent i))
    (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all) (closed : N.dag.Closed all)
    {τ : Tape P} (hi : i ∈ all) (sent : ops i = .update u τ) :
    Ancestor.Current N ops all i x :=
  (account honest sep (N.dag.event_subset closed hi) (N.dag.event_closed _)
    (vis.carries honest (N.dag.event_subset closed hi))).current closed honest hi sent

end Proofs.BeeKEM.Security.Proximity
