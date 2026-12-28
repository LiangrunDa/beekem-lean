module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Common.Route (Initial)
open Proofs.BeeKEM.Security.Batch (Pair)
open Warm (Outcome End)
variable {m n p r q h k : Nat}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path

abbrev Bundle (P : Suite) := (Pair P × Pair P) × Batch.Root.Origin P

def leaf (hh : 1 < h) (i : Wide.Slot q) : Address m q h := focus i ⟨0,Nat.zero_lt_of_lt hh⟩
def crown (hh : 1 < h) (i : Wide.Slot q) : Address m q h := focus i ⟨1,hh⟩

def indices (hh : 1 < h) (m q : Nat) : (Wide.Slot q ⊕ Wide.Slot q) ↪ Address m q h where
  toFun := Sum.elim (leaf hh) (crown hh)
  inj' := by
    rintro (x|x) (y|y) eq <;> simp [leaf, crown, focus] at eq
    · exact congrArg Sum.inl eq
    · exact congrArg Sum.inr eq

def row (hh : 1 < h) (x : Draw P m q h) (i : Wide.Slot q) : Bundle P :=
  ((x.1 (leaf hh i),x.1 (crown hh i)),(x.2 i).1)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

noncomputable def oneLaw : Measure (Bundle P) := (S.pairs.prod S.pairs).prod S.root

instance : IsProbabilityMeasure (oneLaw S) := by unfold oneLaw; infer_instance

theorem zip {A B I : Type} [Fintype I] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun t : (I → A) × (I → B) ↦ fun i ↦ (t.1 i,t.2 i))
      ((Measure.pi fun _ : I ↦ μ).prod (Measure.pi fun _ : I ↦ ν))
      (Measure.pi fun _ : I ↦ μ.prod ν) :=
  (measurePreserving_arrowProdEquivProdArrow A B I (fun _ ↦ μ) (fun _ ↦ ν)).symm _

theorem read_law (hh : 1 < h) (m q : Nat) :
    MeasurePreserving (row (P := P) (m := m) (q := q) hh) (draws S m q h)
      (Measure.pi fun _ : Wide.Slot q ↦ oneLaw S) := by
  have two := Batch.Pool.read_preserving (indices hh m q) S.pairs
  have separate := measurePreserving_sumPiEquivProdPi
    (fun _ : Wide.Slot q ⊕ Wide.Slot q ↦ S.pairs)
  have left := (zip (I := Wide.Slot q) S.pairs S.pairs).comp (separate.comp two)
  have right := measurePreserving_pi (fun _ : Wide.Slot q ↦ rowLaw S m q h)
    (fun _ ↦ S.root) (f := fun _ ↦ Prod.fst)
    (fun _ ↦ measurePreserving_fst)
  exact (zip (I := Wide.Slot q) (S.pairs.prod S.pairs) S.root).comp (left.prod right)

def first (q p : Nat) (room : p ≤ q+1) : Fin p ↪ Wide.Slot q :=
  ⟨fun i ↦ ⟨i.val,i.isLt.trans_le room⟩,fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := q+1)) eq)⟩

theorem first_eq (room : p ≤ q+1) (i : Fin p) :
    Repeated.slot q (i.val+1) = first q p room i := by
  apply Fin.ext
  rw [Repeated.slot_val (i.isLt.trans_le room)]
  rfl

variable [Countable P.PK] [Countable P.SK] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK]

theorem mass (hh : 1 < h) (m : Nat) (room : p ≤ q+1) (E : Set (Bundle P)) :
    (draws S m q h).real {x | ∀ j < p, row hh x (Repeated.slot q (j+1)) ∈ E} =
      (oneLaw S).real E ^ p := by
  have mp : MeasurePreserving (fun x ↦ fun i ↦ row hh x (first q p room i))
      (draws S m q h) (Measure.pi fun _ : Fin p ↦ oneLaw S) :=
    (Batch.Pool.read_preserving (first q p room) (oneLaw S)).comp (read_law S hh m q)
  have eq : {x : Draw P m q h | ∀ j < p, row hh x (Repeated.slot q (j+1)) ∈ E} =
      (fun x ↦ fun i ↦ row hh x (first q p room i)) ⁻¹'
        Set.pi Set.univ (fun _ : Fin p ↦ E) := by
    ext x
    constructor
    · intro yes i _
      change row hh x (first q p room i) ∈ E
      rw [← first_eq room i]
      exact yes i i.isLt
    · intro yes j lt
      rw [first_eq room (⟨j,lt⟩ : Fin p)]
      exact yes _ (Set.mem_univ _)
  have meas : MeasurableSet (Set.pi Set.univ (fun _ : Fin p ↦ E)) := Set.to_countable _ |>.measurableSet
  rw [measureReal_def,eq,mp.measure_preimage meas.nullMeasurableSet,Measure.pi_pi]
  simp [measureReal_def]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial
