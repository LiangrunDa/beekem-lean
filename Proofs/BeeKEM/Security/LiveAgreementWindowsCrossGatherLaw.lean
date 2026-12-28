module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherToggle
public import Proofs.BeeKEM.Security.PhaseTicket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

open MeasureTheory

def switch (p : Fin 1 → Bits (n+1)) (j : Fin 1) (b : Fin (n+1)) :=
  if b = 0 then !p j b else p j b

theorem twice (n : Nat) : Function.Involutive (switch (n := n)) := by
  intro p
  funext j b
  simp [switch]
  split <;> simp_all

def exchange (n : Nat) := (twice n).toPerm

theorem cat_switch (p : Fin 1 → Bits (n+1)) (t : Nat → Bits (n+1)) :
    Phase.cat (exchange n p) t = toggle (Phase.cat p t) 0 := by
  funext j b
  cases j with
  | zero =>
    change Phase.cat (switch p) t 0 b = _
    simp [toggle, Phase.cat, switch]
  | succ j => simp [toggle,Phase.cat]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def cell (n d : Nat) (E : Set Ω) (b : Bool) : Set (Coins Ω (Bits (n+1))) :=
  {ω | ω.1 ∈ E ∧ accumulated ω.2 (d+1) false = b}

theorem measurable_cell (n d : Nat) {E : Set Ω} (hE : MeasurableSet E) (b : Bool) :
    MeasurableSet (cell n d E b) := by
  have sample : Measurable (fun ω : Coins Ω (Bits (n+1)) ↦
      fun i : Fin (d+1) ↦ ω.2 i.val) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.val).comp measurable_snd
  have value := (measurable_of_finite
    (fun p : Fin (d+1) → Bits (n+1) ↦ tally false (List.ofFn p))).comp sample
  exact (hE.preimage measurable_fst).inter ((measurableSet_singleton b).preimage value)

theorem balance (n d : Nat) {E : Set Ω} (hE : MeasurableSet E) :
    (law μ (uniform (n+1))).real (cell n d E false) =
      (law μ (uniform (n+1))).real (cell n d E true) := by
  rw [Phase.split_real _ _ 1 (measurable_cell n d hE false),
    Phase.split_real _ _ 1 (measurable_cell n d hE true), ← Equiv.sum_comp (exchange n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have inv : Phase.attach (exchange n p) ⁻¹' cell n d E false =
      Phase.attach p ⁻¹' cell n d E true := by
    ext ω
    simp only [Set.mem_preimage,cell,Set.mem_ofPred_eq,Phase.attach,cat_switch,
      toggled _ (Nat.succ_pos d)]
    simp
  rw [Phase.block_real,Phase.block_real,inv]

theorem half (n d : Nat) {E : Set Ω} (hE : MeasurableSet E) :
    (law μ (uniform (n+1))).real (cell n d E true) = μ.real E / 2 := by
  have dis : Disjoint (cell n d E false) (cell n d E true) := by
    refine Set.disjoint_left.mpr fun ω left right ↦ ?_
    exact Bool.false_ne_true (left.2.symm.trans right.2)
  have cover : (Prod.fst : Coins Ω (Bits (n+1)) → Ω) ⁻¹' E =
      cell n d E false ∪ cell n d E true := by
    ext ω
    cases eq : accumulated ω.2 (d+1) false <;> simp [cell, eq]
  have fst : MeasurePreserving Prod.fst (law μ (uniform (n+1))) μ := measurePreserving_fst
  have total := fst.measureReal_preimage hE.nullMeasurableSet
  rw [cover, measureReal_union dis (measurable_cell n d hE true), balance μ n d hE] at total
  linarith

variable (B : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1)) (k r : Nat)

theorem joint {E : Set Ω} (hE : MeasurableSet E) (good : (a :: xs).Nodup) :
    (law μ (uniform (n+1))).real {ω | ω.1 ∈ E ∧ Game.Accept k true
      ((B.derived f).game.run (play (parity P n m) a xs r) k (fun _ ↦ false) ω)} =
    if 0 < k ∧ k ≤ r+1 then μ.real E / 2 else 0 := by
  split
  · rename_i valid
    apply Eq.trans _ (half μ n xs.length hE)
    apply congrArg (law μ (uniform (n+1))).real
    ext ⟨x,t⟩
    simp only [Set.mem_ofPred_eq,accept _ _ _ _ _ _ _ _ good,valid.1,valid.2,
      true_and,ideal B f k x t good]
    rfl
  rename_i invalid
  have empty : {ω | ω.1 ∈ E ∧ Game.Accept k true
      ((B.derived f).game.run (play (parity P n m) a xs r) k (fun _ ↦ false) ω)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq,accept _ _ _ _ _ _ _ _ good,Set.notMem_empty,iff_false]
    exact fun h ↦ invalid ⟨h.2.1,h.2.2.1⟩
  rw [empty,measureReal_empty]

theorem probability (good : (a :: xs).Nodup) :
    (law μ (uniform (n+1))).real {ω | Game.Accept k true
      ((B.derived f).game.run (play (parity P n m) a xs r) k (fun _ ↦ false) ω)} =
    if 0 < k ∧ k ≤ r+1 then 1 / 2 else 0 := by
  simpa only [Set.mem_univ,true_and,probReal_univ] using
    joint μ B f k r MeasurableSet.univ good

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
