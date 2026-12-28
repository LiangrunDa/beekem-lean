module

public import Proofs.BeeKEM.Security.LiveAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open MeasureTheory IdealSecret SingleChallenge

variable {Ω : Type} {P : Suite} {n q i : Nat}
  [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

section General

variable {U : Type} [DecidableEq U] (D : Data U Ω P n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)

theorem author_single_eq (μ : Measure Ω) [SFinite μ]
    (ν : Measure (Bits n)) [IsProbabilityMeasure ν] (hi : i ≤ q) (u : U) (b : Bool) :
    (law μ ν).real (D.authorEvent A k i u b) =
      (Position.finiteLaw μ ν q).real (D.authorSingle A k q i u b) := by
  have L := (MeasurePreserving.id μ).prod (FreshTape.preserving ν i)
  have R := Position.scatter_preserving μ ν q
  change (μ.prod (FreshTape.series ν)).real _ = _
  rw [← L.measureReal_preimage (D.authorEvent_past A k i u b).measurableSet.nullMeasurableSet,
    ← R.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg (Measure.real _)
  ext z
  have before : ∀ j < i, FreshTape.replace i z.2 j =
      Position.extend (Position.restrict q z.2.2) z.2.1 j := by
    intro j hj
    rw [FreshTape.replace, Function.update_of_ne hj.ne, Position.read_prefix _ _ _ j (hj.trans_le hi)]
  have same := (D.controller.tree A k z.1).probe_prefix before
  have who := D.targetAuthor_prefix A k z.1 before
  simp only [Set.mem_preimage, authorEvent, authorSingle, Position.event, Position.single,
    Set.mem_ofPred_eq, Position.scatter, Prod.map_fst, Prod.map_snd, id_eq, same, who]
  simp [FreshTape.replace]

variable [Fintype U]

omit [DecidableEq U] in
private theorem partition {X : Type} [MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    {E : Set X} {F : U → Set X} (uniq : ∀ ⦃x⦄, x ∈ E → ∃! u, x ∈ F u)
    (sub : ∀ u, F u ⊆ E) (meas : ∀ u, MeasurableSet (F u)) :
    ρ.real E = ∑ u, ρ.real (F u) := by
  have cover : E = ⋃ u, F u := Set.Subset.antisymm
    (fun _ h ↦ Set.mem_iUnion.mpr (uniq h).exists) (Set.iUnion_subset sub)
  rw [cover]
  exact measureReal_iUnion_fintype (fun u _ diff ↦ Set.disjoint_left.mpr fun _ hu hv ↦
    diff ((uniq (sub u hu)).unique hu hv)) meas

theorem event_sum (ρ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure ρ] (i : Nat) (b : Bool) :
    ρ.real (Position.event (D.controller.tree A k) (Game.Accept k true) i b) =
      ∑ u, ρ.real (D.authorEvent A k i u b) :=
  partition ρ (fun _ h ↦ D.authorEvent_unique A k h) (fun _ _ h ↦ h.2)
    (fun u ↦ (D.authorEvent_past A k i u b).measurableSet)

theorem single_sum (ρ : Measure ((Ω × Position.Prefix (Bits n) q) × Bits n))
    [IsFiniteMeasure ρ] (i : Nat) (b : Bool) :
    ρ.real (Position.single (D.controller.tree A k) (Game.Accept k true) q i b) =
      ∑ u, ρ.real (D.authorSingle A k q i u b) :=
  partition ρ (fun _ h ↦ D.authorSingle_unique A k h) (fun _ _ h ↦ h.2)
    (fun _ ↦ (Set.to_countable _).measurableSet)

end General

variable (D : Data Bool Ω P n)
    (A : Game.Player Bool (Controller.Reply n (Reply Bool P))) (k : Nat)

theorem event_split (ρ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure ρ] (i : Nat) (b : Bool) :
    ρ.real (Position.event (D.controller.tree A k) (Game.Accept k true) i b) =
      ρ.real (D.authorEvent A k i false b) + ρ.real (D.authorEvent A k i true b) := by
  rw [D.event_sum, Fintype.sum_bool, add_comm]

theorem single_split (ρ : Measure ((Ω × Position.Prefix (Bits n) q) × Bits n))
    [IsFiniteMeasure ρ] (i : Nat) (b : Bool) :
    ρ.real (Position.single (D.controller.tree A k) (Game.Accept k true) q i b) =
      ρ.real (D.authorSingle A k q i false b) + ρ.real (D.authorSingle A k q i true b) := by
  rw [D.single_sum, Fintype.sum_bool, add_comm]

end Proofs.BeeKEM.Security.Live.Data
