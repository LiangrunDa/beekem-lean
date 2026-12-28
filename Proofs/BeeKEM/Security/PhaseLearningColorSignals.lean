module

public import Proofs.BeeKEM.Security.PhaseLearningColorBucket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Lottery.AddressSampler (rank)
open Neighborhood (Coord value)

variable {α : Type} {m q B d k : Nat} {S : Labeling α m q B}

def Critical (S : Labeling α m q B) (k : Nat) (c : Coord m q) : Prop :=
  ∃ a b, S.must b c = true ∧ S.site b c = S.site a c ∧ permitted k (S.trace a) c = false

def Attentive (S : Labeling α m q B) (k : Nat) (watch : Fin d → Coord m q) : Prop :=
  ∀ c, S.Critical k c → ∃ i, watch i = c

def fingerprint (use : Access m) (watch : Fin d → Coord m q) (v : Transcript (User m)) :
    Fin (2 ^ d) :=
  rank d (fun i ↦ value (Common.least q use v) (watch i))

def bySignals (S : Labeling α m q B) (watch : Fin d → Coord m q) : Labeling α m q (2^d) :=
  S.recolor (fingerprint S.use watch ∘ S.trace)

variable {watch : Fin d → Coord m q}

theorem same_signals {a b : α} (same : (S.bySignals watch).group a = (S.bySignals watch).group b)
    (i : Fin d) : S.must a (watch i) = S.must b (watch i) :=
  congrFun ((rank d).injective same) i

theorem Attentive.pairs (listen : S.Attentive k watch) (sound : S.Individual k) :
    (S.bySignals watch).WalletPairs k := by
  intro a b same
  apply compatibleWith_iff.mpr
  intro c must eq
  change permitted k (S.trace a) c = true
  by_contra no
  obtain ⟨i,rfl⟩ := listen c ⟨a,b,must,eq,Bool.eq_false_iff.mpr no⟩
  exact no (individual_iff.mp sound _ _ ((same_signals same i).symm.trans must))

theorem Attentive.clear_iff (listen : S.Attentive k watch) (cut : S.ConsistentCut) :
    (S.bySignals watch).Clear k ↔ S.Individual k :=
  ⟨fun ok ↦ (wallet_pairs_iff.mp ok.wallets).1,fun h ↦
    (listen.pairs h).clear (cut.recolor _)⟩

theorem Attentive.of_initial {users : Fin d → User m}
    (leaves : ∀ a x, permitted (q := q) k (S.trace a) (.inl x) = false →
      ∃ i, users i = x)
    (rows : ∀ a b s, (S.need b).row s = true → S.view b s = S.view a s →
      permitted k (S.trace a) (.inr s) = true) :
    S.Attentive k (Sum.inl ∘ users) := by
  rintro (x | s) ⟨a,b,on,eq,no⟩
  · obtain ⟨i,rfl⟩ := leaves _ x no
    exact ⟨i,rfl⟩
  have same : S.view b s = S.view a s := (Prod.mk.inj (Sum.inr.inj eq)).2
  exact (Bool.noConfusion ((rows a b s on same).symm.trans no))

theorem Attentive.all (m q : Nat) {S : Labeling α m q B} :
    S.Attentive k (finSumFinEquiv.symm : Fin ((m+1)+(q+1)) → Coord m q) :=
  fun c _ ↦ ⟨_,finSumFinEquiv.symm_apply_apply c⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
