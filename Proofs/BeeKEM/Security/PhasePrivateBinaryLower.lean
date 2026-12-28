module

public import Proofs.BeeKEM.Security.PhasePrivateWindowUpTo

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open scoped ENNReal
open Phase.Private.Window (UpTo)

noncomputable def deficit (a : Amount) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (-a z k)

def Lower (a : Amount) : Prop := UniformSmall (deficit a)

variable {a c b : Amount}

theorem Close.upTo (same : Close a c) (le : ∀ z k, 1 ≤ k → -c z k ≤ b z k) :
    UpTo (deficit a) (fun z k ↦ ENNReal.ofReal (b z k)) := by
  refine ⟨_,same,fun z k hk ↦ ?_⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  exact le_trans (le_of_eq (show -a z k = -c z k + -(a z k - c z k) by ring))
    (add_le_add (le z k hk) (neg_le_abs _))

theorem Close.deficit (same : Close a c) : UpTo (deficit a) (deficit c) :=
  same.upTo (b := fun z k ↦ -c z k) (fun _ _ _ ↦ le_rfl)

theorem Close.lower (same : Close a c) (ok : Lower c) : Lower a := same.deficit.small ok

theorem Lower.of_upTo (test : ∀ d, ∃ u, Accuracy d u ∧ UpTo (deficit a) u) : Lower a :=
  UpTo.all test

theorem Lower.of_accuracy
    (test : ∀ d, ∃ c b : Amount, Accuracy d (magnitude b) ∧ Close a c ∧
      ∀ z k, 1 ≤ k → -c z k ≤ b z k) : Lower a := by
  apply of_upTo
  intro d
  obtain ⟨c,b,fit,same,le⟩ := test d
  exact ⟨_,fit,(same.upTo le).mono fun _ _ _ ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)⟩

theorem magnitude_le {z k : Nat} (h : c z k = -a z k) :
    magnitude a z k ≤ deficit a z k + deficit c z k := by
  simp only [deficit,magnitude,h,neg_neg]
  rcases le_total 0 (a z k) with yes | no
  · rw [abs_of_nonneg yes]
    exact le_add_self
  rw [abs_of_nonpos no]
  exact le_self_add

theorem paired_upTo (h : ∀ z k, 1 ≤ k → c z k = -a z k)
    {p q : Nat → Nat → ℝ≥0∞} (pos : UpTo (deficit a) p) (neg : UpTo (deficit c) q) :
    UpTo (magnitude a) (fun z k ↦ p z k + q z k) := by
  obtain ⟨u,small,left⟩ := pos
  obtain ⟨v,tiny,right⟩ := neg
  refine ⟨_,small.add tiny,fun z k hk ↦ ?_⟩
  rw [add_add_add_comm]
  refine le_trans ?_ (add_le_add (left z k hk) (right z k hk))
  exact magnitude_le (h z k hk)

theorem paired (h : ∀ z k, 1 ≤ k → c z k = -a z k)
    (pos : Lower a) (neg : Lower c) : UniformSmall (magnitude a) := by
  refine (pos.add neg).mono fun z k hk ↦ ?_
  exact magnitude_le (h z k hk)

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
