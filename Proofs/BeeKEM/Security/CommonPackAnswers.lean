module

public import Proofs.BeeKEM.Security.CommonPackTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Device

variable (D E : Device P n m) (π : ReadTree.Policy (Bits n)) (k : Nat) {s : Slot q}
    {st : Public.State (User m) P} (c : Nat) (r : Request (User m))

theorem response_eq (bound : Limited s st)
    (same : ∀ p, p.op ≤ s.val → D.out p = E.out p) :
    D.response π c r (D.src.plain k st r) = E.response π c r (D.src.plain k st r) := by
  unfold response
  cases hit : (D.src.plain k st r).reply with
  | inl => rfl
  | inr y =>
    cases y with
    | none => rfl
    | some p =>
      have eq := same p (bound.root hit)
      cases r <;> simp only [Sum.map_inr,Option.map_some,eq]

theorem gate_eq (bound : Limited s st)
    (go : endsAt s (r.record (D.src.plain k st r)) = false)
    (same : ∀ i, 0 < i → i ≤ s.val → D.test i = E.test i) :
    let y := D.response π c r (D.src.plain k st r)
    Gate.pass D.test r y = Gate.pass E.test r y := by
  cases r with
  | update u =>
    dsimp only [response]
    cases hit : (D.src.plain k st (.update u)).reply with
    | inr => rfl
    | inl a =>
      cases a with
      | published count e =>
        obtain ⟨pos,le⟩ := bound.published go hit
        cases kind : e.msg <;> simp [Gate.pass,Gate.inspect,kind,same e.id pos le]
      | _ => rfl
  | _ => rfl

end Device

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
