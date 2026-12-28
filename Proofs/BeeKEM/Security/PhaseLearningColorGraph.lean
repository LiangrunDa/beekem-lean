module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Proofs.BeeKEM.Security.PhaseLearningSteadyCoherent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α : Type} {m q B k d : Nat} {S : Labeling α m q B}

def Individual (S : Labeling α m q B) (k : Nat) : Prop :=
  ∀ a, (S.need a).OutsideWallet (S.trace a).log k

def conflicts (S : Labeling α m q B) (k : Nat) : SimpleGraph α where
  Adj a b := a ≠ b ∧ (¬ S.CompatibleWith k a b ∨ ¬ S.CompatibleWith k b a)
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def Proper (S : Labeling α m q B) (k : Nat) : Prop :=
  ∀ ⦃a b⦄, (S.conflicts k).Adj a b → S.group a ≠ S.group b

theorem self_iff (a : α) :
    S.CompatibleWith k a a ↔ (S.need a).OutsideWallet (S.trace a).log k := by
  constructor
  · intro ok x z leak
    exact ⟨(ok x z leak).1,fun j on ↦ (ok x z leak).2 j on rfl⟩
  intro ok x z leak
  exact ⟨(ok x z leak).1,fun j on _ ↦ (ok x z leak).2 j on⟩

theorem wallet_pairs_iff : S.WalletPairs k ↔ S.Individual k ∧ S.Proper k := by
  constructor
  · intro ok
    refine ⟨fun a ↦ (self_iff a).mp (ok a a rfl),?_⟩
    intro a b edge same
    exact edge.2.elim (fun no ↦ no (ok a b same.symm)) (fun no ↦ no (ok b a same))
  rintro ⟨one,proper⟩ a b same
  by_cases eq : a = b
  · subst b
    exact (self_iff a).mpr (one a)
  by_contra no
  exact proper ⟨eq,Or.inl no⟩ same.symm

theorem Coherent.proper_iff (ok : S.Coherent) :
    (∃ D, S.Covers D k) ↔ S.Individual k ∧ S.Proper k :=
  ok.covers_iff.trans wallet_pairs_iff

def recolor (S : Labeling α m q B) (f : α → Fin d) : Labeling α m q d :=
  ⟨S.trace,f,S.cut,S.use⟩

def ConsistentCut (S : Labeling α m q B) : Prop :=
  (S.recolor (fun _ ↦ (0 : Fin 1))).Coherent

theorem ConsistentCut.recolor (h : S.ConsistentCut) (f : α → Fin d) :
    (S.recolor f).Coherent := fun a b _ ↦ h a b rfl

theorem Reached.consistent_through (h : S.Reached) (cut : S.cut = throughRow) :
    S.ConsistentCut :=
  Reached.through (S := S.recolor (fun _ ↦ (0 : Fin 1))) h cut

theorem Reached.consistent_compact (h : S.Reached) (cut : S.cut = Labeling.compact) :
    S.ConsistentCut :=
  Reached.compact (S := S.recolor (fun _ ↦ (0 : Fin 1))) h cut

theorem Reached.consistent_words {W : Nat} (h : S.Reached)
    (D : Phase.Learning.Journal.Words m q W) (cut : S.cut = D.field.cut)
    (listed : ∀ b s, (S.need b).row s = true →
      ∃ i, D.entry s i = Phase.Learning.Journal.word s (S.trace b)) :
    S.ConsistentCut :=
  Reached.words (S := S.recolor (fun _ ↦ (0 : Fin 1))) h D cut listed

theorem ConsistentCut.colorable (h : S.ConsistentCut) :
    (∃ f : α → Fin d, (S.recolor f).Clear k) ↔
      S.Individual k ∧ (S.conflicts k).Colorable d := by
  constructor
  · rintro ⟨f,clear⟩
    obtain ⟨one,proper⟩ := wallet_pairs_iff.mp clear.wallets
    exact ⟨one,⟨SimpleGraph.Coloring.mk f (fun e ↦ proper e)⟩⟩
  rintro ⟨one,⟨color⟩⟩
  refine ⟨color,(h.recolor color).clear_iff.mpr (wallet_pairs_iff.mpr ⟨one,?_⟩)⟩
  exact fun _ _ edge ↦ color.valid edge

theorem ConsistentCut.chromatic (h : S.ConsistentCut) (pos : 0 < d) :
    (∃ D : Online m q d, ∀ a, ((D.planWith S.cut).earliest pos k S.use).ok (S.trace a) = true) ↔
      S.Individual k ∧ (S.conflicts k).chromaticNumber ≤ d := by
  rw [Labeling.exists_iff,SimpleGraph.chromaticNumber_le_iff_colorable]
  exact h.colorable

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
