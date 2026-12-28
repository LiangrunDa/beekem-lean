module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationWire

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "ε" => repeats S m q h
local notation "prob" => originalRate hh K e f k A S

open Registration

variable (p r extra : Draw P m q h → Transcript (User m) → Prop)

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] in
theorem same_empty (zero : n = 0) :
    Endpoint.actual D f B k p true = Endpoint.actual D f B k p false := by
  have : Subsingleton (Bits n) := by
    subst n
    exact ⟨fun x y ↦ funext fun j ↦ Fin.elim0 j⟩
  ext ⟨x,y⟩
  simp only [Endpoint.actual,Set.mem_ofPred_eq,Data.derived_tree]
  rw [Subsingleton.elim (Controller.schedule (fun _ ↦ true) y)
    (Controller.schedule (fun _ ↦ false) y)]

theorem diff_empty (zero : n = 0) : diff (prob p) = 0 := by
  rw [diff,originalRate,originalRate,same_empty hh K e f k A p zero,sub_self]

theorem active_signed
    (ok : ∀ b v, Function.Injective (table v.1) →
      (v ∈ Endpoint.actual D f B k p b → v ∈ Endpoint.actual D f B k r b) ∧
      (v ∈ Endpoint.actual D f B k r b → v ∈ Endpoint.actual D f B k p b ∨
        v ∈ Endpoint.actual D f B k extra b)) :
    ENNReal.ofReal |diff (prob r) - diff (prob p)| ≤
      active n ε + active n ε + active n (mass (prob extra)) := by
  by_cases zero : n = 0
  · rw [diff_empty hh K e f k A S r zero,diff_empty hh K e f k A S p zero]
    simp [active,zero]
  simp only [active,ite_eq_right zero]
  exact signed hh K e f k A S p r extra ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
