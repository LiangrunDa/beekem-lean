module

public import Proofs.BeeKEM.Security.CommonPackDevice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Device

variable (D E : Device P n m) (π : ReadTree.Policy (Bits n)) (k : Nat) (s : Slot q)

def AgreesUntil : Prop :=
  ∀ (st : Public.State (User m) P) (c : Nat) (r : Request (User m)),
    Limited s st →
    let a := D.src.plain k st r
    let y := D.response π c r a
    endsAt s (r.record a) = false → D.pass r y = true →
      a = E.src.plain k st r ∧ y = E.response π c r a ∧ E.pass r y = true

theorem prefix_eq (ok : D.AgreesUntil E π k s)
    (c : Nat) (st : Public.State (User m) P) (a : Phase.Play (User m) P n)
    (bound : Limited s st) (yes : (D.trace π k c st a).guess = true) :
    throughRow s (E.trace π k c st a).log = throughRow s (D.trace π k c st a).log := by
  induction a generalizing st c with
  | stop => rfl
  | ask r next ih =>
    rw [trace,trace]
    rw [trace] at yes
    dsimp only [Transcript.record] at yes ⊢
    rw [throughRow,throughRow,record_eq E.src D.src k st r]
    cases go : endsAt s (r.record (D.src.plain k st r)) with
    | true => simp
    | false =>
      split at yes
      · rename_i hit
        obtain ⟨eq,read,pass⟩ := ok st c r bound go hit
        rw [← eq,← read,ite_eq_left pass,ite_eq_left hit]
        simp only [Bool.false_eq_true,↓reduceIte]
        exact congrArg (_ :: ·) (ih _ _ _ (bound.step go) yes)
      · contradiction

end Device

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
