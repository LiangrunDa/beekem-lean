module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyTwo
public import Proofs.BeeKEM.Security.PhaseLearningSteadyWords

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Phase.Learning (Replayed Preserves)
open Phase.Learning.Journal (word key)

variable {α : Type} {m q B W k : Nat} {S : Labeling α m q B}

def compact : Slice m q := fun i xs ↦ key (throughRow i xs)

theorem compact_causal : Causal (m := m) (q := q) compact :=
  fun _ _ _ same ↦ congrArg Phase.Learning.Journal.key same

def Reached (S : Labeling α m q B) : Prop := ∀ a, Replayed (S.trace a)

theorem Reached.through (h : S.Reached) (cut : S.cut = throughRow) : S.Coherent := by
  intro a b _ s _ view
  rw [Labeling.view,Labeling.view,cut] at view
  have l := h a
  have r := h b
  have same := l.equal_at r view
  refine ⟨fun _ ↦ same.initial l.toGround r.toGround,?_⟩
  intro j edge
  refine ⟨same.row l.toGround r.toGround edge,?_⟩
  rw [Labeling.view,Labeling.view,cut,
    ← Phase.Learning.Journal.take l.serial (Nat.succ_pos _) edge.lt,view,
    Phase.Learning.Journal.take r.serial (Nat.succ_pos _) edge.lt]

theorem Reached.by_word (h : S.Reached)
    (separate : ∀ a b, S.group a = S.group b → ∀ s, (S.need b).row s = true →
      S.view a s = S.view b s → word s (S.trace a) = word s (S.trace b))
    (based : ∀ a b s, word s (S.trace a) = word s (S.trace b) → S.view a s = S.view b s) :
    S.Coherent := by
  intro a b group s on view
  have eq := separate a b group s on view
  constructor
  · intro x
    rw [← Phase.Learning.Journal.initial_iff (h a),
      ← Phase.Learning.Journal.initial_iff (h b),eq]
    exact id
  intro j edge
  refine ⟨?_,based a b j (Phase.Learning.Journal.earlier (h a) (h b) eq edge.lt)⟩
  rw [← Phase.Learning.Journal.row_iff (h b),← eq]
  exact (Phase.Learning.Journal.row_iff (h a)).mpr edge

theorem Reached.compact (h : S.Reached) (cut : S.cut = Labeling.compact) : S.Coherent := by
  apply h.by_word
  · intro a b group s on view
    rw [Labeling.view,Labeling.view,cut] at view
    exact view
  intro a b s eq
  rw [Labeling.view,Labeling.view,cut]
  exact eq

theorem view_iff_row {F : Feature m q W} (cut : S.cut = F.cut) (a b : α) (s : Slot q) :
    S.view a s = S.view b s ↔ F.row (S.trace a) s = F.row (S.trace b) s := by
  simp only [view,cut,Feature.row,Feature.cut,Sum.inr.injEq,Prod.mk.injEq,true_and]
  refine ⟨fun eq ↦ ?_,congrArg (Feature.key m)⟩
  have same := congrArg (Feature.unpack W) eq
  rwa [Feature.unpack_key,Feature.unpack_key,Option.some.injEq] at same

theorem need_subset (S : Labeling α m q B) {a : α} {s : Slot q}
    (on : (S.need a).row s = true) :
    (Phase.Learning.least q (S.trace a)).row s = true := by
  obtain ⟨j,⟨⟨x,c,_,ask⟩,up⟩,path⟩ := Common.least_row.mp on
  exact Phase.Learning.row_iff.mpr ⟨j,⟨⟨x,c,rfl,ask⟩,up⟩,rosterLeast_row.mpr path⟩

theorem Coherent.of_feature {F : Feature m q W} (cut : S.cut = F.cut)
    (keep : ∀ a b, S.group a = S.group b → Preserves F (S.trace a) (S.trace b)) :
    S.Coherent := by
  intro a b group s on same
  obtain ⟨leaf,earlier⟩ := keep a b group s (S.need_subset on)
    ((view_iff_row cut a b s).mp same)
  exact ⟨leaf,fun j edge ↦ (earlier j edge).imp_right (view_iff_row cut a b j).mpr⟩

theorem Reached.words (h : S.Reached) (D : Phase.Learning.Journal.Words m q W)
    (cut : S.cut = D.field.cut)
    (listed : ∀ b s, (S.need b).row s = true → ∃ i, D.entry s i = word s (S.trace b)) :
    S.Coherent := by
  apply h.by_word
  · intro a b group s on view
    have eq := (view_iff_row cut a b s).mp view
    simp only [Feature.row,Sum.inr.injEq,Prod.mk.injEq,true_and] at eq
    exact D.same (listed b s on) (Phase.Learning.Journal.Words.injective eq)
  intro a b s eq
  apply (view_iff_row cut a b s).mpr
  simp only [Feature.row,Sum.inr.injEq,Prod.mk.injEq,true_and]
  exact congrArg (Phase.Learning.Journal.Words.tag ∘ D.find s) eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
