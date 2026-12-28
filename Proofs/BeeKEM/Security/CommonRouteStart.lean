module

public import Proofs.BeeKEM.Security.CommonRouteBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (R : Branch P m q h X) (F : X → Component m q)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def event (D : Draw P m q h → ReadTree (Bits n) (Transcript (User m))) (i : Nat) :
    Set (Coins (Draw P m q h) (Bits n)) :=
  {w | (F (R w.1)).Accept ((D w.1).eval (ReadTree.cut i w.2))}

theorem past (D : Draw P m q h → ReadTree (Bits n) (Transcript (User m))) (i : Nat) :
    Past i (event R F D i) := by
  intro x y eq
  simp only [event, Set.mem_ofPred_eq, eq.1, ReadTree.cut_prefix eq.2]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

def Ready (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) : Prop :=
  ∀ᵐ x ∂draws S m q h, Common.Ready (F (R x)) hh K e f (A (Derived.tags x)) k x

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

def tree (x : Draw P m q h) :=
  firstTree (F (R x)) hh g fill k A pad x

theorem first (b : Bool) :
    rate R F hh g fill k A pad S 0 b = (law (draws S m q h) (uniform n)).real
      (event R F (tree R F hh g fill k A pad) (cut q b)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := cut q b
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    (F (R w.1)).test ((firstTree (F (R w.1)) hh g fill k A pad w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : event R F (tree R F hh g fill k A pad) cut =
      Prod.map id (Position.restrict (q+1)) ⁻¹' E := by
    ext w
    have le : cut ≤ q+1 := by
      unfold cut Common.cut
      split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [event, tree, E, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, id_eq,
      same, Component.Accept]
  have pre' : wrap R F hh g fill k A pad 0 b =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : matrix g (F (R w.1.1.1)).mask w.1.1.1 w.2 0 = raw g w.1.1.1 := by
      funext j
      simp [matrix]
    simp only [wrap, run, full, zero, E, cut, execute,
      firstTree, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  rw [rate, pre', pre]
  exact ((fst.comp drop).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

variable {R F hh S A k g} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} [Countable X]
    (go : Matches g e f) (v : Two.Consistent S K)
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (stable : Stable R F) (scope : Ready R F hh k A S K e f)

include go v limit room stable scope in
theorem start (guess : ∀ i t, (F i).Accept t → t.guess = true) (b : Bool) :
    let D := generate m q h hh K e
    (law (draws S m q h) (uniform n)).real
      (event R F (D.derivedView f (fun x ↦ A (Derived.tags x)) k) (cut q b)) =
      rate R F hh g fill k A pad S 0 b := by
  intro D
  let μ := draws S m q h
  let ν := law μ (uniform n)
  let change := fun x ↦ recoinAll (F (R x)).mask.allow x
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have resample : MeasurePreserving change μ μ :=
    adaptive R R _ (fun i ↦ recoinAll_preserving S (F i).mask.allow) stable
  have keep : MeasurePreserving (Prod.map change id) ν ν :=
    resample.prod (MeasurePreserving.id _)
  rw [first, ← keep.measureReal_preimage (past _ _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and
    (resample.quasiMeasurePreserving.ae scope))).mono fun ω ok ↦ ?_
  have eq : R (change ω.1) = R ω.1 := (stable _ _).mp rfl
  obtain ⟨valid,pr⟩ := ok
  change Common.Ready (F (R (change ω.1))) hh K e f (A (Derived.tags (change ω.1))) k (change ω.1) at pr
  rw [eq] at pr
  simp only [event, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, id_eq, eq]
  exact replay_iff (F (R ω.1)) hh g fill k A pad go valid limit room (guess _) pr
    (ReadTree.cut (cut q b) ω.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
