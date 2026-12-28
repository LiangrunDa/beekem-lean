module

public import Proofs.BeeKEM.Security.CommonPackReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

def Before (s : Slot q) (M N : Mask m q) : Prop :=
  M.initial = N.initial ∧ ∀ i < s, M.row i = N.row i

def partialMask (s : Slot q) (N : Mask m q) : Mask m q :=
  ⟨N.initial,fun i ↦ if i < s then N.row i else false⟩

variable {s : Slot q} {M N : Mask m q}

theorem Before.truncated (same : Before s M N) : Before s M (Pack.partialMask s N) := by
  exact ⟨same.1,fun i lt ↦ (same.2 i lt).trans (ite_eq_left lt).symm⟩

theorem Before.kept (same : Before s M N) {a : Address m q h} (off : M.mark a = false) :
    (partialMask s N).mark a = false := by
  rcases a with u | ⟨i,l⟩ | ⟨i,l⟩
  · exact congrFun same.1.symm u |>.trans off
  · contradiction
  · change (if i < s then N.row i else false) = false
    split
    · exact (same.2 i ‹_›).symm.trans off
    · rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
