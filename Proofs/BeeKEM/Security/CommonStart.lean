module

public import Proofs.BeeKEM.Security.CommonView
public import Proofs.BeeKEM.Security.SelectStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (F : Component m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)
variable (S : Sources P Unit)

theorem first (b : Bool) :
    prob F hh g fill k A pad S 0 b = (law (draws S m q h) (uniform n)).real
      (Position.stage (firstTree F hh g fill k A pad) F.Accept (cut q b)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := cut q b
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    F.test ((firstTree F hh g fill k A pad w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (firstTree F hh g fill k A pad) F.Accept cut =
      Prod.map id (Position.restrict (q+1)) ⁻¹' E := by
    ext w
    have le : cut ≤ q+1 := by
      unfold cut Common.cut
      split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [Position.stage, E, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, id_eq,
      same, Component.Accept]
  have pre' : {w | full F hh g fill k A pad 0 b w = true} =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : matrix g F.mask w.1.1.1 w.2 0 = raw g w.1.1.1 := by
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
    (room : Nat.clog 2 (q+2) < h) (scope : Covered F hh K e f S A k)

include go v limit room scope

theorem start (guess : ∀ t, F.Accept t → t.guess = true) (b : Bool) :
    let D := generate m q h hh K e
    (law (draws S m q h) (uniform n)).real
      (Position.stage (D.derivedView f (fun x ↦ A (Derived.tags x)) k) F.Accept (cut q b)) =
      prob F hh g fill k A pad S 0 b := by
  intro D
  let M := F.mask
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have change := recoinAll_preserving S (M.allow (h := h))
  have keep : MeasurePreserving (Prod.map (recoinAll M.allow) id) ν ν :=
    change.prod (MeasurePreserving.id _)
  rw [first, ← keep.measureReal_preimage (Position.stage_past _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and
    (change.quasiMeasurePreserving.ae scope))).mono fun ω ok ↦ ?_
  exact replay_iff F hh g fill k A pad go ok.1 limit room guess ok.2
    (ReadTree.cut (cut q b) ω.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
