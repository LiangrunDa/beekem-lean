module

public import Proofs.BeeKEM.Security.PositionLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Position

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {Ω K T : Type} (D : Ω → ReadTree K T) (P : T → Prop) (i : Nat)

def sensitive : Set (Coins Ω K) :=
  {ω | ∃ f, (D ω.1).continuation i ω.2 = some f ∧ ∃ u v, P (f u) ∧ ¬ P (f v)}

theorem sensitive_past : Past i (sensitive D P i) := by
  intro x y eq
  simp only [sensitive, Set.mem_ofPred_eq, ReadTree.continuation, eq.1,
    ReadTree.probe_prefix _ eq.2]

theorem sensitive_of_change (b c : Bool) :
    event D P i b ⊆ event D P i c ∪ sensitive D P i := by
  intro ω hb
  by_cases hc : ω ∈ event D P i c
  · exact Or.inl hc
  right
  simp only [event, Set.mem_ofPred_eq] at hb hc
  cases eq : (D ω.1).probe i ω.2 with
  | none => simp [eq, observe] at hb
  | some p =>
    obtain ⟨x, f⟩ := p
    refine ⟨f, by simp [ReadTree.continuation, eq],
      if b then x else ω.2 i, if c then x else ω.2 i, ?_, ?_⟩
    · simpa only [eq, observe] using hb
    · simpa only [eq, observe] using hc

theorem stable_iff (ω : Coins Ω K) :
    ω ∉ sensitive D P i ↔ ∀ f, (D ω.1).continuation i ω.2 = some f →
      ∀ u v, P (f u) ↔ P (f v) := by
  constructor
  · intro h f hf u v
    constructor
    · intro hu
      exact Classical.byContradiction fun hv ↦ h ⟨f,hf,u,v,hu,hv⟩
    · intro hv
      exact Classical.byContradiction fun hu ↦ h ⟨f,hf,v,u,hv,hu⟩
  · rintro stable ⟨f,hf,u,v,hu,hv⟩
    exact hv ((stable f hf u v).mp hu)

theorem changes_iff (ω : Coins Ω K) (once : (D ω.1).Once (fun _ ↦ True)) :
    ω ∈ sensitive D P i ↔ ∃ v,
      ¬ (P ((D ω.1).eval (ReadTree.cut i ω.2)) ↔
         P ((D ω.1).eval (ReadTree.cut (i+1) (Function.update ω.2 i v)))) := by
  have atValue (v : K) :
      match (D ω.1).probe i ω.2 with
      | none => (D ω.1).eval (ReadTree.cut i ω.2) =
          (D ω.1).eval (ReadTree.cut (i+1) (Function.update ω.2 i v))
      | some (x,f) => (D ω.1).eval (ReadTree.cut i ω.2) = f x ∧
          (D ω.1).eval (ReadTree.cut (i+1) (Function.update ω.2 i v)) = f v := by
    have eq : ∀ j < i, Function.update ω.2 i v j = ω.2 j :=
      fun j hj ↦ Function.update_of_ne hj.ne _ _
    have ok := once.probe_spec i (Function.update ω.2 i v)
    rw [ReadTree.probe_prefix _ eq, ReadTree.cut_prefix eq, Function.update_self] at ok
    exact ok
  rw [← not_iff_not, stable_iff, not_exists]
  simp only [not_not, ReadTree.continuation]
  cases hit : (D ω.1).probe i ω.2 with
  | none =>
    simp only [hit] at atValue
    simp [← atValue]
  | some z =>
    obtain ⟨x,f⟩ := z
    simp only [hit] at atValue
    simp only [Option.map_some, Option.some.injEq, forall_eq']
    constructor
    · intro all v
      rw [(atValue v).1, (atValue v).2]
      exact all x v
    · intro go u v
      have eq (z : K) : P (f x) ↔ P (f z) := by
        rw [← (atValue z).1, ← (atValue z).2]
        exact go z
      exact (eq u).symm.trans (eq v)

variable [MeasurableSpace Ω] [MeasurableSpace K]
    (ρ : Measure (Coins Ω K)) [IsFiniteMeasure ρ]

theorem sensitive_bound :
    |ρ.real (event D P i true) - ρ.real (event D P i false)| ≤ ρ.real (sensitive D P i) := by
  have le (b c : Bool) : ρ.real (event D P i b) ≤
      ρ.real (event D P i c) + ρ.real (sensitive D P i) :=
    (measureReal_mono (sensitive_of_change D P i b c)).trans (measureReal_union_le ..)
  rw [abs_le]
  constructor <;> linarith only [le true false, le false true]

end Proofs.BeeKEM.Security.Position
