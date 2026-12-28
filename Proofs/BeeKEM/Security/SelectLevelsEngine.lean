module

public import Proofs.BeeKEM.Security.SelectLevelsMonitor
public import Proofs.BeeKEM.Security.SelectLevelsLaw
public import Proofs.BeeKEM.Security.SelectLevelsCostEngine
public import Proofs.BeeKEM.Security.PathBoundaryFlex
public import Proofs.BeeKEM.Security.PathBoundaryOutput
public import Proofs.BeeKEM.Security.SelectSupply

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def rowSource (M : Profile m q) (j : Slot q) :
    Boundary.Source P (Plain.Reserve P n m q h) h (Wide.count m q h) where
  depth := M.keep j
  top w := Wide.root w.1.1.1 j
  rest w :=
    let x := w.1.1.1
    Wide.cells (Wide.table x) x j

variable (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i j : Slot q) (b : Bool)

def execute (tab : Table P m q h) (bk : Book P) (I : Public.Inputs (User m) P)
    (B : Player P n m) (a : Plain.Grid n q h) (p : Position.Prefix (Bits n) (q+1)) : Bool :=
  test ((tree M hh fill k pad tab bk I B a).eval
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend p pad)))

def full (s : Nat) (w : Plain.Reserve P n m q h) : Bool :=
  let x := w.1.1.1
  execute M test hh fill k pad i b (table x) (book M.leaves x) (stage M hh fill x s)
    (A (Derived.tags x)) (matrix g M x w.2 s) w.1.1.2

def observe (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n) : Bool :=
  let x := w.1.1.1
  execute M test hh fill k pad i b (rebuild M j x pool vs) (book M.leaves x)
    (render M hh fill j pool x vs) B (blend g M x w.2 j aux d) w.1.1.2

theorem blend_congr (x : Draw P m q h) (a : Plain.Grid n q h) (aux : P.PK)
    {d d' : Fin h → Bits n} (eq : ∀ l : Fin h, l.val < M.keep j → d l = d' l) :
    blend g M x a j aux d = blend g M x a j aux d' := by
  unfold blend
  congr 1
  funext l
  split
  · exact eq l ‹_›
  rfl

theorem observe_eq (K : Keys P) (x : Sample P n m q h) (a : Plain.Grid n q h)
    (d d' : Fin h → Bits n) (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
    (now : c = if j.val < s then min h (M.keep j) else 0)
    (eq : ∀ l : Fin h, l.val < M.keep j → d' l = pick g x d c l) :
    observe M test hh g fill k pad i j b x.2 (x.1.1.2,a) x.1.1.1.1.1
      (A (Function.update (Derived.tags x.1.1.2.1.1) j x.1.1.1.1.1))
      (given M fill j x c) d' =
      full M test hh g fill k A pad i b s (scene M K j x, Function.update a j d) := by
  simp only [observe, full, scene, book_same]
  rw [blend_congr M g j _ _ _ eq, render_eq M hh K fill j x s c range now,
    rebuild_eq M K j x fill c, blend_eq g M K j x a d s c range now, tags_eq M K j x]

section Flex

variable (enc : P.DK → Bits n)

def flexCell : Flex.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe pool w aux vs d :=
    observe M test hh (derived enc) fill k pad i j b pool w aux
      (A (Function.update (Derived.tags w.1.1.1) j aux)) vs (enc ∘ d)

theorem flex_run (K : Keys P) (w : FlexTrial P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1)
    (now : c = if j.val < s then min h (M.keep j) else 0) :
    (flexCell M test hh fill k A pad i j b enc).run c ((rowSource M j).load w) =
      full M test hh (derived enc) fill k A pad i b s (refreshFlex enc (scene M K j) j w) := by
  let t := (rowSource M j).load w
  let d' := enc ∘ fun l : Fin h ↦ if l.val < c then t.2 l
    else P.share t.1.1.1.1.1.1 (t.1.1.2 l).1.2
  refine observe_eq M test hh (derived enc) fill k A pad i j b K
    (stripFlex w) w.1.1.1.2.2 (enc ∘ w.2) d' s c range now ?_
  intro l active
  simp only [d', Function.comp_apply, t, Boundary.Source.load, Boundary.Source.put,
    rowSource, active, ↓reduceIte, pick, stripFlex, derived]
  split <;> rfl

end Flex

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def prob (S : Sources P Unit) (s : Nat) : ℝ :=
  (Plain.reserve S n m q h).real {w | full M test hh g fill k A pad i b s w = true}

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
