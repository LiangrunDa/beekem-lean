module

public import Proofs.BeeKEM.Security.PlainSeparate
public import Proofs.BeeKEM.Security.SelectCoinsLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

structure Mask (m q : Nat) where
  initial : User m → Bool
  row : Slot q → Bool

variable (M : Mask m q)

def Mask.mark : Address m q h → Bool
  | .inl u => M.initial u
  | .inr (.inl _) => true
  | .inr (.inr (i, _)) => M.row i

def Mask.allow (j : Slot q) (a : Address m q h) : Bool :=
  !M.row j || M.mark a

def fromSlot (j : Slot q) (a : Address m q h) : Feed m q h :=
  if M.mark a then use j a else .inl a

theorem fromSlot_injective (j : Slot q) :
    Function.Injective (fromSlot (h := h) M j) := by
  suffices Function.LeftInverse (undo j) (fromSlot (h := h) M j) from this.injective
  intro a
  unfold fromSlot
  split
  · rcases a with u | ⟨i,l⟩ | ⟨i,l⟩
    · simp [use, undo]
    · simp [use, undo]
    · by_cases eq : i = j
      · subst i
        simp [use, undo, focus]
      · by_cases lt : i < j <;> simp [use, undo, eq, lt, focus]
  · rfl

def assign (j : Slot q) (s : Supply P m q h) : Names P m q h :=
  fun a ↦ Sum.elim s.1 (Sum.elim s.2.1 s.2.2) (fromSlot M j a)

theorem assign_keep (j : Slot q) (s : Supply P m q h) {a : Address m q h}
    (keep : M.mark a = false) : assign M j s a = s.1 a := by
  simp [assign, fromSlot, keep]

theorem assign_old (j : Slot q) (s : Supply P m q h) {a : Address m q h}
    (earlier : old j a) (marked : M.mark a = true) :
    assign M j s a = s.2.1 (code m q h a) := by
  rw [assign, fromSlot, ite_eq_left marked]
  exact merge_old j s earlier

theorem assign_now (j : Slot q) (s : Supply P m q h) (l : Fin h)
    (active : M.row j = true) : assign M j s (focus j l) = s.2.2 l := by
  rw [assign, fromSlot, ite_eq_left (show M.mark (focus j l) = true from active)]
  exact merge_focus j s l

theorem assign_later {i j : Slot q} (lt : j < i) (s : Supply P m q h) (l : Fin h) :
    assign M j s (focus i l) = s.1 (focus i l) := by
  rw [assign, fromSlot]
  split
  · exact merge_later lt s l
  · rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]

theorem assign_preserving (h : Nat) (j : Slot q)
    (μ : Measure (Batch.Pair P)) [IsProbabilityMeasure μ] :
    MeasurePreserving (assign (P := P) M j)
      ((Measure.pi fun _ : Address m q h ↦ μ).prod
        ((Measure.pi fun _ : Index m q h ↦ μ).prod (Measure.pi fun _ : Fin h ↦ μ)))
      (Measure.pi fun _ : Address m q h ↦ μ) := by
  let f : Address m q h ↪ Feed m q h := ⟨fromSlot M j, fromSlot_injective M j⟩
  exact (Batch.Pool.read_preserving f μ).comp
    ((stitch (I := Address m q h) (J := Index m q h ⊕ Fin h) μ).comp
      ((MeasurePreserving.id _).prod (stitch μ)))

end Proofs.BeeKEM.Security.Live.Wide.Select
