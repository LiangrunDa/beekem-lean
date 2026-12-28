module

public import Proofs.BeeKEM.Security.PlainView
public import Proofs.BeeKEM.Security.LaterScope

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Later (Ready known book)

theorem replay_iff (hh : 0 < h) {K : Keys P} {e : P.SK ↪ Bits n} {k : Nat}
    {x : Draw P m q h} {A : Player P n m} (fill : P.SK) (pad : Bits n)
    (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    (v : Valid K x) (ready : Ready hh K e Data.unchanged A k x)
    (i : Slot q) (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let view := D.derivedView Data.unchanged (fun _ ↦ A) k x
    Screen.Accept k i.val (view.eval p) ↔
      Screen.Accept k i.val ((firstTree hh e fill k A pad i x).eval p) := by
  intro D view
  have eq := firstTree_eq hh e fill k A pad i queries room v
  dsimp only at eq
  rw [← eq]
  exact Screen.view_iff (known (book hh i x)) D Data.unchanged k
    A x (Screen.Accept k i.val) (fun _ ht ↦ ht.1.2) (ready i) p

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def rate (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (A : Player P n m) (k : Nat) (b : Bool) : ℝ :=
  (generate m q h hh K e).controller.source.game.outputProb
    (law (draws S m q h) (uniform n)) A k true (fun _ ↦ b)

def Scope (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (A : Player P n m) (k : Nat) : Prop :=
  ∀ᵐ x ∂draws S m q h, Ready hh K e Data.unchanged A k x

theorem scope_of_policy (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (S : Sources P Unit) (k : Nat) {A : Player P n m}
    (queries : Game.QueryBound A (q+1)) (policy : Archive.Policy A) :
    Scope (q := q) hh K e S A k :=
  ae_of_all _ fun x ↦ Later.ready_of_policy hh K e _ _ k x queries policy

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (pad : Bits n) (i : Slot q)
variable (S : Sources P Unit)

theorem first (b : Bool) :
    prob hh e fill k A pad i S 0 b = (law (draws S m q h) (uniform n)).real
      (Position.stage (firstTree hh e fill k A pad i) (Screen.Accept k i.val) (FlexEnd.At.cut i b)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := FlexEnd.At.cut i b
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    Screen.judge k i.val ((firstTree hh e fill k A pad i w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (firstTree hh e fill k A pad i) (Screen.Accept k i.val) cut =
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
  have pre' : {w | full hh e fill k A pad i 0 b w = true} =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : matrix e w.1.1.1 w.2 0 = raw e w.1.1.1 := by
      funext j
      rw [matrix, ite_eq_right (Nat.not_lt_zero _)]
    simp only [full, replay, min_eq_left (Nat.zero_le _), zero, E, cut, execute,
      firstTree, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  rw [prob, pre', pre]
  exact ((fst.comp drop).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

variable {S hh e A k} {K : Keys P} (v : Two.Consistent S K)
    (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)
    (scope : Scope (q := q) hh K e S A k)

include v queries room scope

theorem slice_eq (b : Bool) :
    let D := generate m q h hh K e
    Screen.slice D Data.unchanged (fun _ ↦ A) k (draws S m q h) i.val b =
      prob hh e fill k A pad i S 0 b := by
  intro D
  rw [first, Screen.slice]
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and scope)).mono fun ω ok ↦ ?_
  exact replay_iff hh fill pad queries room ok.1 ok.2 i (ReadTree.cut (FlexEnd.At.cut i b) ω.2)

theorem start :
    diff (rate (q := q) hh K e S A k) =
      ∑ j : Slot q, diff (prob hh e fill k A pad j S 0) := by
  let D := generate m q h hh K e
  have sum := Screen.sum D Data.unchanged (fun _ ↦ A) k (draws S m q h) (fun _ ↦ queries)
  unfold Data.derivedEvent at sum
  rw [D.original] at sum
  refine sum.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ congrArg diff ?_
  exact funext (slice_eq fill pad j v queries room scope)

end Proofs.BeeKEM.Security.Live.Wide.Plain
