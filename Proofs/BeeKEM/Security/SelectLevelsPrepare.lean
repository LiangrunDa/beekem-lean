module

public import Proofs.BeeKEM.Security.SelectLevelsViews

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open AllowedTargets (combine)
open Flex.Machine (target answer)
open Cost (Tick)
open Finset

namespace Trials

variable {L R : Nat} {X B Ω : Type}

abbrev Site (L R h : Nat) := Fin L × Fin R × Bool × Fin h

def pick (L R h : Nat) : Trials L R h (Site L R h) :=
  fun r a b l ↦ (r,a,b,l)

def eval (L R h : Nat) (a : Flex.Machine.Address)
    (f : Fin (L*R) → Bool → Fin h → Bool) :=
  match target (L*R) h a with
  | none => false
  | some t => answer t.branch (f t.index t.branch t.layer)

theorem eval_eq (u : Trials L R h X) (a : Flex.Machine.Address) (f : X → Bool) :
    eval L R h a (fun j b l ↦ f (combine u j b l)) =
      Averaging.play (L*R) h (fun _ ↦ h) (compile u).table f a.1 a.2 := by
  by_cases hj : a.1 < L*R
  · by_cases hl : a.2 < 2*h
    · by_cases lt : a.2 < h
      · simp [eval, Flex.Machine.target, hj, hl, lt, Averaging.play, compile, Batch.Path.plan,
          Averaging.Row.slot, Averaging.Slot.play, answer]
      · have back : a.2 - h < h := by omega
        simp [eval, Flex.Machine.target, hj, hl, lt, back, Averaging.play, compile, Batch.Path.plan,
          Averaging.Row.slot, Averaging.Slot.play, answer]
    · simp [eval, Flex.Machine.target, hj, hl, Averaging.play]
  · simp [eval, Flex.Machine.target, hj, Averaging.play]

theorem reindex (u : Trials L R h X) (H : X → Bool → ℝ) (b : Bool) :
    (compile (pick L R h)).prob (fun x ↦ H (u x.1 x.2.1 x.2.2.1 x.2.2.2)) b =
      (compile u).prob H b := by
  unfold Averaging.Sampler.prob Averaging.uniform
  congr 1
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun l _ ↦ ?_
  change j ∈ range (L*R) at hj
  simp only [compile, dite_eq_left (mem_range.mp hj), Averaging.Row.slot, Batch.Path.plan]
  split_ifs <;> rfl

theorem run_law [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Trials L R h X)
    (call : Trials L R h (Bool → Ω → Bool)) (H : X → Bool → ℝ)
    (law : ∀ r a b l w, μ.real {ω | call r a b l w ω = true} = H (u r a b l) w) (w : Bool) :
    ((Averaging.draw (L*R) h).prod μ).real {x | eval L R h x.1
        (fun j b l ↦ combine call j b l w x.2) = true} =
      (compile u).prob H w := by
  let g := fun x : Site L R h ↦ call x.1 x.2.1 x.2.2.1 x.2.2.2
  have eq : Averaging.primitiveProb μ g =
      fun x ↦ H (u x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    funext fun x ↦ funext (law _ _ _ _)
  rw [← reindex, ← eq, Averaging.Sampler.prob, ← Averaging.run_law (fun _ _ ↦ measurable_of_countable _)]
  apply congrArg (Measure.real _)
  ext x
  exact iff_of_eq (congrArg (· = true) (eval_eq (pick L R h) x.1 (fun y ↦ g y w x.2)))

end Trials

namespace Meter

abbrev Place (m q : Nat) := Profile m q × Slot q
abbrev Supply (P : Suite) (n m q h : Nat) :=
  Batch.Pool.Private P (Plain.Reserve P n m q h) n h (count m q h)

variable {L : Nat} (G : Groups m q L) (i : Slot q)

def places : Fin (L*(i.val+1)) → Place m q :=
  combine (fun r a ↦ (G.profile r, Fin.castLE i.isLt a))

variable (s : Place m q)

def source : Boundary.Source P (Plain.Reserve P n m q h) h (count m q h) :=
  rowSource s.1 s.2

def prepareTape (x : Supply P n m q h) : Tick (Supply P n m q h) :=
  let side := x.1.2.1.1.1
  let vs := Cost.Path.table fun l : Fin h ↦
    (⟨if l.val < s.1.keep s.2 then x.2 l else Wide.cells (Wide.table side) side s.2 l,
      12⟩ : Tick _)
  ⟨((((x.1.1.1.1, Wide.root side s.2),x.1.1.2),x.1.2),vs.value),vs.steps + 10⟩

theorem prepareTape_value (x : Supply P n m q h) :
    (prepareTape s x).value = (source s).put x := by
  simp only [prepareTape, Cost.Path.table_value]
  rfl

def prepBound (h : Nat) := h*15+2+10+4

def localize {Y : Type} (x : Supply P n m q h × Y) : Tick (Supply P n m q h × Y) :=
  let v := prepareTape s x.1
  ⟨(v.value,x.2),v.steps+4⟩

def localRoot (x : Groups.RootTape P n m q h) : Tick (Groups.RootTape P n m q h) :=
  let v := prepareTape s x.1.1.1
  ⟨(((v.value,x.1.1.2),x.1.2),x.2),v.steps+4⟩

theorem localize_value {Y : Type} (x : Supply P n m q h × Y) :
    (localize s x).value = (source s).localTape x := by
  simp only [localize,prepareTape_value]
  rfl

theorem localRoot_value (x : Groups.RootTape P n m q h) :
    (localRoot s x).value = (source s).side x := by
  simp only [localRoot,prepareTape_value]
  rfl

theorem localize_steps {Y : Type} (x : Supply P n m q h × Y) :
    (localize s x).steps ≤ prepBound h :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.Path.table_steps (p := 12) fun _ ↦ le_rfl) 10) 4

theorem localRoot_steps (x : Groups.RootTape P n m q h) :
    (localRoot s x).steps ≤ prepBound h :=
  localize_steps s (x.1.1.1,x.2)

theorem prep_poly {h : Nat → Nat} (ph : PolyBound h) :
    PolyBound (fun z ↦ prepBound (h z)) :=
  (((ph.mul (PolyBound.const 15)).add (PolyBound.const 2)).add
    (PolyBound.const 10)).add (PolyBound.const 4)

end Meter

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
