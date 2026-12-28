module

public import Proofs.BeeKEM.Security.LaterScope
public import Proofs.BeeKEM.Security.LaterEnd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Varying

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n) (i : Slot q)
variable (S : Sources P Unit)

theorem first (b : Bool) :
    prob hh fill k A enc pad i S 0 b = (law (draws S m q h) (uniform n)).real
      (Position.stage (firstTree hh fill k A enc i) (Screen.Accept k i.val) (FlexEnd.At.cut i b)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := FlexEnd.At.cut i b
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    Screen.judge k i.val ((firstTree hh fill k A enc i w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (firstTree hh fill k A enc i) (Screen.Accept k i.val) cut =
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
      same, Screen.judge_iff]
  have pre' : {w | full hh fill k A enc pad i 0 b w = true} =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : matrix w.1.1.1 w.2 0 = raw w.1.1.1 := by
      funext j
      rw [matrix, ite_eq_right (Nat.not_lt_zero _)]
    simp only [full, replay, min_eq_left (Nat.zero_le _), zero, E, cut, execute,
      firstTree, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  rw [prob, pre', pre]
  exact ((fst.comp drop).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

variable {S hh A k enc} {K : Keys P} {e : P.SK ↪ Bits n} {decode : Bits n → P.SK}

def Scope (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (decode : Bits n → P.SK) (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat) :
    Prop := ∀ᵐ x ∂draws S m q h,
      Ready hh K e (Derived.transform enc decode) (A (Derived.tags x)) k x

omit [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins] in
theorem scope_of_policy (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK) (S : Sources P Unit) (k : Nat)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (policy : ∀ t, Archive.Policy (A t)) :
    Scope hh K e enc decode S A k :=
  ae_of_all _ fun x ↦ ready_of_policy hh K e _ _ k x (queries _) (policy _)

variable (parse : Function.LeftInverse decode e) (v : Two.Consistent S K)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (scope : Scope hh K e enc decode S A k)

include parse v queries room scope

theorem slice_eq (b : Bool) :
    let D := generate m q h hh K e
    Screen.slice D (Derived.transform enc decode) (fun x ↦ A (Derived.tags x)) k
      (draws S m q h) i.val b = prob hh fill k A enc pad i S 0 b := by
  intro D
  rw [first, Screen.slice]
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and scope)).mono fun ω ok ↦ ?_
  exact replay_iff hh parse fill queries room ok.1 ok.2 i (ReadTree.cut (FlexEnd.At.cut i b) ω.2)

theorem start :
    diff (Derived.rate hh K e enc decode S A k) =
      ∑ j : Slot q, diff (prob hh fill k A enc pad j S 0) := by
  let D := generate m q h hh K e
  refine (Screen.sum D (Derived.transform enc decode) (fun x ↦ A (Derived.tags x)) k
    (draws S m q h) (fun x ↦ queries (Derived.tags x))).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ congrArg diff ?_
  exact funext (slice_eq fill pad j parse v queries room scope)

end Proofs.BeeKEM.Security.Live.Wide.Later
