module

public import Proofs.BeeKEM.Security.CommonPackPrefix
public import Proofs.BeeKEM.Security.CommonPackAlign

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

variable {R : Decoder P n m q h L B} {F : Test P n m q h L}

structure Conforms (R : Decoder P n m q h L B) (F : Test P n m q h L) : Prop where
  complete : SafeComplete R F
  aligned : Aligned F → Aligned (run R F)

theorem Complete.conforms (ok : Complete R F) : Conforms R F :=
  ⟨ok.safe R F, ok.aligned⟩

noncomputable def restrict (F : Test P n m q h L) : Test P n m q h L := by
  classical
  exact fun j b r v ↦ if Agrees v.side.1.1.1 then F j b r v else false

theorem SafeComplete.restrict (ok : SafeComplete R F) : Complete R (Pack.restrict F) := by
  intro j b r v yes
  unfold Pack.restrict at yes
  split at yes
  · exact ok _ _ _ _ ‹_› yes
  · contradiction

theorem aligned_restrict (ok : Aligned F) : Aligned (restrict F) := by
  intro j b r pool w tags l vs us a d foc early except
  by_cases valid : Agrees w.1.1.1
  · simp only [restrict,valid,ite_true]
    exact ok j b r pool w tags l vs us a d foc early except
  · simp [restrict,valid,Public.Layer.Paired]

theorem SafeComplete.checked_conforms (ok : SafeComplete R F) (e : P.SK ↪ Bits n) :
    Conforms (checked e R) F := by
  have valid : SafeComplete (checked e R) F := by
    intro j b r v side yes
    simp only [checked,(agrees_iff e _).mpr side,ite_true,ok j b r v side yes]
  refine ⟨valid,fun align ↦ ?_⟩
  have eq : run (checked e R) F = run (checked e R) (Pack.restrict F) := by
    funext j b i v
    by_cases keep : Agrees v.side.1.1.1
    · simp only [run,Pack.restrict,keep,ite_true]
    · simp only [run,checked,agrees_iff,keep,ite_false]
  rw [eq]
  exact valid.restrict.aligned (aligned_restrict align)

theorem SafeComplete.total (ok : SafeComplete R F) (j : Slot q) (b : Bool)
    (v : Input P n m q h) (clean : Agrees v.side.1.1.1) :
    ∑ i, bit (run R F j b i v) = ∑ r, bit (F j b r v) := by
  simpa only [run,Pack.restrict,clean,ite_true] using Pack.total R _ j b v ok.restrict

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
