module

public import Proofs.BeeKEM.Security.SelectLevelsRectangles

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Profile

variable (M N : Profile m q)

def merge : Profile m q :=
  ⟨fun x ↦ M.initial x || N.initial x, fun j ↦ max (M.keep j) (N.keep j)⟩

theorem merge_comm : M.merge N = N.merge M := by
  simp only [merge, Bool.or_comm, max_comm]

theorem merge_self : M.merge M = M := by simp [merge]

theorem merge_mark (a : Address m q h) :
    (M.merge N).mark a = true ↔ M.mark a = true ∨ N.mark a = true := by
  rcases a with x|z|⟨j,l⟩ <;> simp [merge,mark,lt_max_iff]

end Profile

namespace Evidence

variable {M N B : Profile m q} {j : Slot q}

theorem Stronger.merge (l : Stronger h n B M) (r : Stronger h n B N) :
    Stronger h n B (M.merge N) := by
  refine ⟨fun x mark ↦ ?_,fun a lt ↦ ?_⟩
  · rcases Bool.or_eq_true_iff.mp mark with p|p
    · exact l.1 x p
    exact r.1 x p
  simp only [Profile.merge]
  rcases le_total (M.keep a) (N.keep a) with le|le
  · rw [max_eq_right le]
    exact r.2 _ lt
  rw [max_eq_left le]
  exact l.2 _ lt

end Evidence

namespace Criterion.Boundary

open Evidence

variable {i : Slot q} (B : Boundary m h i)

def wants (c : B.Next) (M : Profile m q) : Prop :=
  match c.val with
  | .inl x => M.initial x = true
  | .inr a => B.val.keep (Fin.castLE i.isLt a) < M.keep (Fin.castLE i.isLt a)

theorem earliest (T : Set (Profile m q)) (deep : ∃ M ∈ T, h ≤ M.keep i) :
    ∃ c : B.Next, (∃ M ∈ T, B.wants c M) ∧
      ∀ M ∈ T, ∀ N ∈ T, B.wants c M → ∀ E : Evidence m q h,
        E.Valid (M.merge N) → extendAt i B.val c.val E := by
  by_contra none
  have leaf : ∀ M ∈ T, ∀ x, M.initial x = true → B.val.initial x = true := by
    intro M mem x mark
    apply Bool.eq_true_of_not_eq_false
    intro off
    apply none
    refine ⟨⟨.inl x,off⟩,⟨M,mem,mark⟩,?_⟩
    intro N _ D _ on E valid
    exact valid.1 x (Bool.or_eq_true_iff.mpr (.inl on))
  have prev : ∀ a : Slot q, a.val ≤ i.val → ∀ M ∈ T, min (M.keep a) h ≤ B.val.keep a := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro le M mem
      apply le_of_not_gt
      intro high
      obtain ⟨room,below⟩ := lt_min_iff.mp high
      have old : ∀ N ∈ T, Stronger h a.val B.val N := fun N t ↦
        ⟨leaf N t,fun j lt ↦ ih j (show j < a from lt) (lt.le.trans le) N t⟩
      apply none
      refine ⟨⟨.inr ⟨a.val,Nat.lt_succ_of_le le⟩,below⟩,⟨M,mem,room⟩,?_⟩
      intro N nl D dl want E valid
      have gt : B.val.keep a < N.keep a := want
      exact (valid.2 a).mono ((Nat.succ_le_of_lt gt).trans (le_max_left _ _))
        ((old N nl).merge (old D dl)) le_rfl
  obtain ⟨M,mem,top⟩ := deep
  exact B.property.2.not_ge ((le_min top le_rfl).trans (prev i le_rfl M mem))

end Criterion.Boundary

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
