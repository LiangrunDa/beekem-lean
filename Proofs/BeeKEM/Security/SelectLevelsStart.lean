module

public import Proofs.BeeKEM.Security.SelectLevelsCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q)
variable {K : Keys P} {x : Draw P m q h} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n}

theorem tree_eq {B : Player P n m} (limit : Game.QueryBound B (q+1))
    (room : Nat.clog 2 (q+2) < h) (v : Valid K x) (e : P.SK ↪ Bits n) :
    let C := monitor M (table x) (book M.leaves x) B
    let I := (generate m q h hh K e).publicInputs (adjust M x)
    let J := expose fill (book M.leaves x) (Plain.clip q h (stage M hh fill x 0))
    I.tree C k = J.tree C k := by
  intro C I J
  have many := Plain.positive (open_range hh K e (adjust M x) k limit room)
  have ls : Screen.Lists I := by
    intro u ps
    simp [I, Data.publicInputs, Function.comp_def]
  exact Gate.player_both_tree (check M (table x)) (known (book M.leaves x)) many (J := J) rfl
    (fun p ok ↦ Levels.compare M hh fill p.op p.author p.tree v ok.1.1
      ⟨ok.2, ok.1.2.2.1, ok.1.2.1⟩ ok.1.2.2.2)
    ls (lists _ _ _) (Select.agrees M.leaves hh fill v e _)

variable (go : Matches g e f) (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h) (pos : ∀ t, test t = true → t.guess = true)

include go limit room in
theorem firstTree_eq (v : Valid K x) :
    let B := monitor M (table x) (book M.leaves x) (A (Derived.tags x))
    (generate m q h hh K e).derivedView f (fun _ ↦ B) k (adjust M x) =
      firstTree M hh g fill k A pad x := by
  intro B
  have bound : Game.QueryBound B (q+1) := queries _ _ _ (limit _)
  have many := Plain.positive (open_range hh K e (adjust M x) k bound room)
  have eq := tree_eq M hh fill k (limit (Derived.tags x)) room v e
  dsimp only at eq
  unfold Data.derivedView firstTree tree
  dsimp only
  rw [← eq]
  refine many.tree_roots.fill_eq fun p ok ↦ ?_
  have va : Valid K (adjust M x) := v
  have good := And.intro ok.2 ok.1.2.2.1
  rw [Plain.root_eq hh e pad va p ok.1.2.1 good, Plain.read, ite_eq_left good,
    Plain.read, ite_eq_left good, Plain.raw, go]
  rfl

include go limit room pos in
theorem replay_iff (v : Valid K x)
    (ready : Ready M hh K e f (A (Derived.tags x)) k (adjust M x) (fun t ↦ test t = true))
    (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let view := D.derivedView f (fun y ↦ A (Derived.tags y)) k (adjust M x)
    test (view.eval p) = true ↔ test ((firstTree M hh g fill k A pad x).eval p) = true := by
  intro D view
  have eq := firstTree_eq M hh g fill k A pad go limit room v
  dsimp only at eq
  rw [← eq]
  exact Gate.view_both_iff (check M (table x)) (known (book M.leaves x))
    D f k (A (Derived.tags x)) (adjust M x) (fun t ↦ test t = true) pos
    (fun y score ↦ (ready y score).1) (fun y score ↦ (ready y score).2) p

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

def Scope (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) : Prop :=
  ∀ᵐ x ∂draws S m q h, Ready M hh K e f (A (Derived.tags x)) k x (fun t ↦ test t = true)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem first (b : Bool) :
    prob M test hh g fill k A pad i b S 0 = (law (draws S m q h) (uniform n)).real
      (Position.stage (firstTree M hh g fill k A pad) (fun t ↦ test t = true)
        (FlexEnd.At.cut i b)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := FlexEnd.At.cut i b
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    test ((firstTree M hh g fill k A pad w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (firstTree M hh g fill k A pad) (fun t ↦ test t = true) cut =
      Prod.map id (Position.restrict (q+1)) ⁻¹' E := by
    ext w
    have le : cut ≤ q+1 := by
      have := i.isLt
      unfold cut FlexEnd.At.cut
      split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [Position.stage, E, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, id_eq, same]
  have pre' : {w | full M test hh g fill k A pad i b 0 w = true} =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : matrix g M w.1.1.1 w.2 0 = raw g w.1.1.1 := by
      funext j l
      simp [matrix]
    simp only [full, zero, E, cut, execute, firstTree, Set.mem_ofPred_eq, Set.mem_preimage,
      Function.comp_apply]
  rw [prob, pre', pre]
  exact ((fst.comp drop).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

variable {M hh S A k g test}

include go limit room pos in
theorem start (v : Two.Consistent S K) (scope : Scope M test hh k A S K e f) (b : Bool) :
    let D := generate m q h hh K e
    (law (draws S m q h) (uniform n)).real
      (Position.stage (D.derivedView f (fun x ↦ A (Derived.tags x)) k)
        (fun t ↦ test t = true) (FlexEnd.At.cut i b)) =
      prob M test hh g fill k A pad i b S 0 := by
  intro D
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have change := adjust_preserving M S h
  have keep : MeasurePreserving (Prod.map (adjust M) id) ν ν :=
    change.prod (MeasurePreserving.id _)
  rw [first, ← keep.measureReal_preimage (Position.stage_past _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and
    (change.quasiMeasurePreserving.ae scope))).mono fun ω ok ↦ ?_
  exact replay_iff M test hh g fill k A pad go limit room pos ok.1 ok.2
    (ReadTree.cut (FlexEnd.At.cut i b) ω.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
