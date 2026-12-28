module

public import Proofs.BeeKEM.Security.SelectView

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (F : Plan m q L) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q) (r : Fin L)
variable (S : Sources P Unit)

theorem first (b : Bool) :
    prob F hh g fill k A pad i r S 0 b = (law (draws S m q h) (uniform n)).real
      (Position.stage (firstTree F hh g fill k A pad i r) (accept F.part k i r) (FlexEnd.At.cut i b)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := FlexEnd.At.cut i b
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    judge F.part k i r ((firstTree F hh g fill k A pad i r w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (firstTree F hh g fill k A pad i r) (accept F.part k i r) cut =
      Prod.map id (Position.restrict (q+1)) ⁻¹' E := by
    ext w
    have le : cut ≤ q+1 := by
      have := i.isLt
      unfold cut FlexEnd.At.cut
      split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [Position.stage, E, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, id_eq,
      same, judge_iff]
  have pre' : {w | full F hh g fill k A pad i r 0 b w = true} =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : matrix g (F.mask i r) w.1.1.1 w.2 0 = raw g w.1.1.1 := by
      funext j
      simp [matrix]
    simp only [full, zero, E, cut, execute,
      firstTree, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  rw [prob, pre', pre]
  exact ((fst.comp drop).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

variable {F hh S A k g} {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
    (go : Matches g e f) (v : Two.Consistent S K) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (scope : Scope F hh K e f S A k)

include go v limit room scope

theorem slice_eq (b : Bool) :
    let D := generate m q h hh K e
    slice D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) F.part i r b =
      prob F hh g fill k A pad i r S 0 b := by
  intro D
  let M := F.mask i r
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have change := recoinAll_preserving S (M.allow (h := h))
  have keep : MeasurePreserving (Prod.map (recoinAll M.allow) id) ν ν :=
    change.prod (MeasurePreserving.id _)
  rw [first, slice, ← keep.measureReal_preimage (Position.stage_past _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and
    (change.quasiMeasurePreserving.ae scope))).mono fun ω ok ↦ ?_
  exact replay_iff F hh g fill k A pad i r go ok.1 limit room ok.2
    (ReadTree.cut (FlexEnd.At.cut i b) ω.2)

theorem start :
    let D := generate m q h hh K e
    diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) =
      ∑ j : Slot q, ∑ a : Fin L, diff (prob F hh g fill k A pad j a S 0) := by
  intro D
  refine (Select.sum D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) F.part
    (fun x ↦ limit (Derived.tags x))).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ congrArg diff ?_
  exact funext (slice_eq fill pad j a go v limit room scope)

end Proofs.BeeKEM.Security.Live.Wide.Select
