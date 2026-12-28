import Scratch.BeeKEMPPT.Research.lineage.StableSeat

namespace Proofs.BeeKEM.Security.StableSeat.Cut

open Finset Proximity
variable {U : Type} {P : Suite} {x y : U} {z : Nat → Bool}
    {a b t : Tree U P} {p : P.PK}

def Taken (z : Nat → Bool) : Tree U P → Prop
  | .leaf .. | .tomb _ => True
  | .empty => False
  | .node l r _ => if z l.depth then Taken z r else Taken z l

def Full (z : Nat → Bool) (t : Tree U P) :=
  Taken z t ∧ ∀ j, t.depth ≤ j → z j = false

theorem full (at₀ : At x z t) : Full z t := by
  refine ⟨?_,at₀.2⟩
  have h := at₀.1
  clear at₀
  induction t with
  | node l r _ il ir =>
    rw [Walk] at h
    rw [Taken]
    split at h <;> simp_all
  | _ => simp_all [Taken,Walk]

theorem unique (u : At x z t) (v : At y z t) : x = y := by
  have h := u.1
  have k := v.1
  clear u v
  induction t with
  | node l r _ il ir =>
    rw [Walk] at h k
    split at h <;> simp_all
  | _ => simp_all [Walk]

def Keeps (z : Nat → Bool) (t a : Tree U P) :=
  Full z t → Full z a ∧ ∀ y, At y z a → At y z t

theorem refl : Keeps z t t := fun h ↦ ⟨h,fun _ ht ↦ ht⟩
theorem step (ab : Keeps z a b) (bt : Keeps z b t) : Keeps z a t :=
  fun h ↦ ⟨(bt (ab h).1).1,fun y hy ↦ (ab h).2 y ((bt (ab h).1).2 y hy)⟩

theorem shape (eq : skeleton p a = skeleton p t) : Keeps z t a := by
  have trim (b : Tree U P) : Taken z (skeleton p b) ↔ Taken z b := by
    induction b <;> simp_all [skeleton,Taken]
  have fixed : Full z a ↔ Full z t := by
    simp only [Full,← trim a,← trim t,← skeleton.depth p t,← skeleton.depth p a,eq]
  exact fun h ↦ ⟨fixed.mpr h,fun _ ha ↦ (same eq).mp ha⟩

theorem reserve : Keeps z t t.grow := by
  intro h
  refine ⟨?_,fun _ ha ↦ StableSeat.grow.mp ha⟩
  rw [Tree.grow]
  split
  · exact h
  simp only [Full,Taken,Tree.depth,h.2 _ le_rfl, Bool.false_eq_true,↓reduceIte]
  exact ⟨h.1,fun j hj ↦ h.2 j (by omega)⟩

theorem insert : Keeps z t (t.fill x p) := by
  have hold : Taken z t → Taken z (t.fill x p) ∧ ∀ y, Walk y z (t.fill x p) → Walk y z t := by
    induction t with
    | node l r _ il ir =>
      rw [Tree.fill]
      split_ifs <;> by_cases h : z l.depth <;> simp_all [Taken,Walk]
    | _ => simp [Tree.fill,Taken,Walk]
  intro h
  exact ⟨⟨(hold h.1).1,by rw [Tree.depth_fill];exact h.2⟩,
    fun y ha ↦ ⟨(hold h.1).2 y ha.1,h.2⟩⟩

variable [DecidableEq U]

theorem erase : Keeps z t (t.removeMember x) := by
  have hold : Taken z t → Taken z (t.removeMember x) ∧
      ∀ y, Walk y z (t.removeMember x) → Walk y z t := by
    induction t with
    | node l r _ il ir =>
      rw [Tree.removeMember]
      split <;> simp only [Taken,Walk,Tree.depth_remove] <;> split_ifs <;> simp_all
    | leaf => rw [Tree.removeMember];split <;> simp [Taken,Walk]
    | _ => simp [Tree.removeMember,Taken,Walk]
  intro h
  exact ⟨⟨(hold h.1).1,by rw [Tree.depth_remove];exact h.2⟩,
    fun y ha ↦ ⟨(hold h.1).2 y ha.1,h.2⟩⟩

theorem one (m : Message U P) : Keeps z t (Batch.applyOne t m) := by
  cases m with
  | add => rw [Batch.applyOne];split;exact step reserve (step insert reserve);exact refl
  | remove => exact erase
  | update _ path _ => exact shape (skeleton.splice path.personal _ _ _ _)

theorem pass (ms : List (Message U P)) : Keeps z t (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact refl
  | cons m ms ih => exact step (one m) ih

theorem merge {n : Nat} (fit : Fits t n) (k : P.PK) (ms : List (Message U P)) :
    Keeps z t (Batch.merge t ms) := by
  have blank (b : Tree U P) (xs : List U) : Keeps z b (Batch.reblank b xs) := by
    induction xs generalizing b with
    | nil => exact refl
    | cons u us ih => exact step erase (ih _)
  unfold Batch.merge
  dsimp only
  exact step (pass ms) (step (shape (skeleton.reorder k _ _)) (step (blank _ _)
    (shape (skeleton.finish k ((((fit.pass ms).reorder _).reblank _).space)))))

variable {N : Network U P} {all S B : View} {K : Keys P} {ops : Nat → Action U P}

theorem before (hon : N.Honest K ops all) (inc : S ⊆ all) (bar : Barrier N.dag B S)
    (occ : Full z (N.materialize B)) :
    Full z (N.materialize S) ∧ ∀ y, At y z (N.materialize S) →
      At y z (N.materialize B) ∧ ∀ i ∈ S \ B, ¬ (N.msg i).Removes y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S = B
    · subst S
      simp [occ]
    have hs : S.Nonempty := (Finset.sdiff_nonempty.mpr
      (show ¬ S ⊆ B from fun le ↦ eq (Finset.Subset.antisymm le bar.sub))).mono Finset.sdiff_subset
    have lt := N.dag.prior_lt hs
    obtain ⟨filled,back⟩ := ih _ lt (lt.1.trans inc) (bar.restrict (bar.le_prior eq) lt.1)
    have stage : Keeps z (N.materialize (N.dag.prior S)) (N.materialize S) ∧
        ∀ y, At y z (N.materialize S) → ∀ i ∈ N.dag.batch S, ¬ (N.msg i).Removes y := by
      have form : N.materialize S =
          if S = N.dag.atEvent (S.max' hs) then
            (N.msg (S.max' hs)).apply (N.materialize (N.dag.prior S))
          else Batch.merge (N.materialize (N.dag.prior S)) (N.payload S) := by
        rw [Network.materialize,dite_eq_left hs]
      rw [form]
      split
      · rename_i he
        obtain ⟨enabled,send⟩ := hon _ (inc (S.max'_mem hs))
        have cut := (congrArg N.dag.prior he).trans (N.dag.prior_event _)
        rw [cut,send,Action.apply_send,← Action.applyOne_send (materialize_fits _ _).perfect enabled,
          ← send]
        refine ⟨one _,?_⟩
        intro y alive i hi bad
        rw [congrArg N.dag.batch he,N.dag.batch_event,Finset.mem_singleton] at hi
        subst i
        apply live alive.1
        cases e : N.msg (S.max' hs) <;>
          simp [e,Message.Removes,Batch.applyOne,Tree.key_remove] at bad ⊢
        exact fun h ↦ (h bad).elim
      · refine ⟨merge (materialize_fits _ _) N.initial _,?_⟩
        intro y alive i hi bad
        apply live alive.1
        rw [Batch.key_merge,ite_eq_left (Batch.out_iff.mpr
          ⟨N.msg i,N.mem_payload.mpr ⟨i,hi,rfl⟩,bad⟩)]
    obtain ⟨done,older⟩ := stage.1 filled
    refine ⟨done,fun y alive ↦ ?_⟩
    obtain ⟨at₀,gone⟩ := back y (older y alive)
    refine ⟨at₀,fun i hi ↦ ?_⟩
    obtain ⟨inside,after⟩ := mem_sdiff.mp hi
    rw [← N.dag.partition S] at inside
    exact (mem_union.mp inside).elim (fun h ↦ gone i (mem_sdiff.mpr ⟨h,after⟩)) (stage.2 y alive i)

theorem no_regression (hon : N.Honest K ops all) (inc : S ⊆ all) (bar : Barrier N.dag B S)
    (closed : N.dag.Closed S) (occ : At x z (N.materialize B))
    (later : At y z (N.materialize S)) (latest : (N.materialize S).key y = some p)
    (sep : ∀ i ∈ S \ B, (N.msg i).Rotates y → (N.msg i).fresh ≠ some (y,p)) :
    x = y ∧ (N.materialize B).key y = some p := by
  obtain ⟨here,no_drop⟩ := (before hon inc bar (full occ)).2 y later
  have fix (i) (hi : i ∈ S \ B) : Fixed y (N.msg i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨si,bi⟩ := mem_sdiff.mp hi
      have sub : N.dag.past i ⊆ S := closed i si
      have live₀ := (through hon (sub.trans inc) (bar.restrict (bar.prior i si bi) sub)
        (fun j hj ↦ ih j (N.dag.ranked (mem_sdiff.mp hj).1) (sdiff_subset_sdiff_left B sub hj))).mpr here
      refine ⟨?_,no_drop _ hi⟩
      obtain ⟨ok,send⟩ := hon i (inc si)
      rw [send]
      cases hv : ops i with
      | update | remove => simp [Action.send,Message.Adds]
      | add a u k =>
        change ¬ y = u
        rintro rfl
        rw [hv] at ok
        exact live live₀.1 ok.2
  refine ⟨unique occ here,StableSeat.old hon inc bar (fun i hi h ↦ ?_) latest⟩
  apply sep i hi _ h
  have not_add := (fix _ hi).1
  cases msg : N.msg i <;>
    simp [msg,Message.fresh,Message.Adds,Message.Rotates] at h not_add ⊢
  · exact (not_add h.1.symm).elim
  exact h.1.symm

#print axioms before
#print axioms no_regression

open Live Live.Wide Live.Wide.Origin Live.Wide.Select.Levels.Lineage

variable {m q h : Nat} {hh : 0 < h} {v : BeeKEM.Sample (User m) P}
    {seed : Draw P m q h} {u w : User m}

theorem initial (ok : Allocated hh seed v) (inj : Function.Injective (table seed))
    (inc : S ⊆ v.seen) (bar : Barrier v.net.dag B S) (closed : v.net.dag.Closed S)
    (occ : At u z (v.net.materialize B)) (later : At w z (v.net.materialize S))
    (key : (v.net.materialize S).key w = some (table seed (.inl w))) :
    u = w ∧ (v.net.materialize B).key w = some (table seed (.inl w)) := by
  refine no_regression v.honest inc bar closed occ later key (fun i hi rot eq ↦ ?_)
  have id := inc (mem_sdiff.mp hi).1
  have ee : i+1 ∈ v.net.issued v.seen w := issued_succ_iff.mpr ⟨id,.inr rot⟩
  have value : v.net.personal w (i+1) = some (table seed (.inl w)) :=
    by simp [Network.personal,eq]
  have tag : Archive.entry v.net (i+1) = some i := by
    cases msg : v.net.msg i <;> simp [msg,Message.Rotates,Archive.entry,Network.isUpdate] at rot ⊢
  have phys := inj (ok.leaf _ _ _ ee value)
  rw [tag] at phys
  contradiction

#print axioms initial
end Proofs.BeeKEM.Security.StableSeat.Cut
