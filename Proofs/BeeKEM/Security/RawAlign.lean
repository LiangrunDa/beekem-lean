module

public import Proofs.BeeKEM.Security.Raw

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw

open MeasureTheory IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

theorem aligned_difference {Ω : Type} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f g u v : Ω → Bool)
    (point : ∀ x, (f x = g x ∧ u x = v x) ∨ (f x = u x ∧ g x = v x)) :
    μ.real {x | f x = true} - μ.real {x | g x = true} =
      μ.real {x | u x = true} - μ.real {x | v x = true} := by
  have union : {x | f x = true} ∪ {x | v x = true} =
      {x | u x = true} ∪ {x | g x = true} := by
    ext x
    rcases point x with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, or_comm]
  have inter : {x | f x = true} ∩ {x | v x = true} =
      {x | u x = true} ∩ {x | g x = true} := by
    ext x
    rcases point x with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, and_comm]
  rw [sub_eq_sub_iff_add_eq_add, ← measureReal_union_add_inter
    (Set.to_countable {x | v x = true}).measurableSet, union, inter,
    measureReal_union_add_inter (Set.to_countable {x | g x = true}).measurableSet]

variable {P : Suite} {W : Type} {n h N : Nat}

def hide (w : Sample P W n h N) : Private P W n h N := (w.1.1, w.2)

namespace Delivery

variable (D : Delivery P W n h N)

def versions (c : Nat) (w : Sample P W n h N) :=
  Path.frames D.fill w.1.1.1.1.1.2 (Pool.place D.fill w.1.2 w.1.1.2) c

def values (k : Nat) (s : Private P W n h N) (j : Fin h) :=
  if j.val < k then s.2 j else D.encode (s.1.2 j).1.2

def phase (c k : Nat) (w : Sample P W n h N) : Bool :=
  D.observe w.1.2 w.1.1.1.2 (D.versions c w) (D.values k (hide w))

theorem diagonal (c : Nat) (w : Sample P W n h N) : D.phase c c w = D.run c w := rfl

theorem focus (c : Nat) (w : Sample P W n h N) (j : Fin h) :
    (D.versions c w j).focus = (w.1.1.2 j).1.1 := by
  simp only [versions, Path.frames]
  split <;> rfl

theorem prior (i : Fin h) (w : Sample P W n h N) (j : Fin h) (lt : j < i) :
    D.versions i.val w j = D.versions h w j := by
  simp only [versions, Path.frames, ite_eq_left (Fin.lt_def.mp lt), ite_eq_left j.isLt]

theorem off (i : Fin h) (s : Private P W n h N) (j : Fin h) (ne : j ≠ i) :
    D.values i.val s j = D.values (i.val+1) s j := by
  unfold values
  have diff := mt Fin.ext ne
  split_ifs <;> first | rfl | omega

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def rate (c k : Nat) : ℝ :=
  (samples S n h N).real {w | D.phase c k w = true}

theorem rate_self (c : Nat) : D.rate S c c = D.prob S c := rfl

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem isolate (align : D.Aligned) (i : Fin h) :
    D.prob S i.val - D.rate S i.val (i.val+1) = D.rate S h i.val - D.rate S h (i.val+1) := by
  rw [← D.rate_self]
  unfold rate
  apply aligned_difference
  intro w
  exact align i w.1.2 w.1.1.1.2 (D.versions i.val w) (D.versions h w)
    (D.values i.val (hide w)) (D.values (i.val+1) (hide w))
    (fun j ↦ (D.focus i.val w j).trans (D.focus h w j).symm)
    (D.prior i w) (D.off i (hide w))

end Delivery
end Proofs.BeeKEM.Security.Raw
