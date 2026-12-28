module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

open MeasureTheory SingleChallenge

variable {Ω : Type} [MeasurableSpace Ω]
    (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (good : (a :: b :: xs).Nodup) (k r d : Nat)
    (limit : Cycles.budget xs.length (chain r d) ≤ q+1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (pos : 0 < k) (small : k ≤ r)

local notation "A" => Cycles.actor a b xs (chain r d)

def support (a b : User m) (xs : List (User m)) (q : Nat) : Set (Mask m q) :=
  {M | 0 < (law μ (uniform (n+1))).real {ω |
    let t := (D.derived f).game.run (Cycles.actor a b xs (chain r d)) k (fun _ ↦ false) ω
    received q xs.length t = M ∧ Game.Accept k true t}}

include good limit pos small

theorem support_eq :
    support D f k r d μ a b xs q = Set.range (description m q xs.length r d) := by
  ext M
  constructor
  · intro possible
    by_contra missing
    have empty : {ω | let t := (D.derived f).game.run A k (fun _ ↦ false) ω
        received q xs.length t = M ∧ Game.Accept k true t} = ∅ := by
      ext ω
      exact iff_of_false (fun hit ↦ missing (hit.1 ▸ every D f good k r d limit ω)) id
    simp only [support,Set.mem_ofPred_eq,empty,measureReal_empty,lt_self_iff_false] at possible
  · rintro ⟨v,rfl⟩
    simp only [support,Set.mem_ofPred_eq,scored D f good k r d limit v μ pos small]
    positivity

theorem support_card :
    (support D f k r d μ a b xs q).ncard = 2^d := by
  rw [support_eq D f good k r d limit μ pos small]
  exact description_card m limit

theorem support_original :
    {M : Mask m q | 0 < (law μ (uniform (n+1))).real {ω |
      let t := D.controller.source.game.run A k (fun _ ↦ false) ω
      received q xs.length t = M ∧ Game.Accept k true t}}.ncard = 2^d := by
  rw [← D.original]
  exact support_card D Data.unchanged good k r d limit μ pos small

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
