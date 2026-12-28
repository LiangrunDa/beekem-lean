module

public import Proofs.BeeKEM.Security.FocusStep
public import Proofs.BeeKEM.Security.LiveSelectiveReads
public import Proofs.BeeKEM.Security.ScreenTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Focus

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery

variable {P : Suite} {n m q h k L d M : Nat}

abbrev Access (m : Nat) := User m → Nat → Prop

def Protects (ok : Checks m q) (use : Access m) (k : Nat)
    (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ a c, use a c → Query.challenge a c (i.val+1) ∈ t.log →
    Query.update a (i.val+1) ∈ t.log → Game.Accept k true t → ok i t = true

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat)

theorem realized (x : Ω) (t : Nat → Bits n) (i : Nat) {v : Bits n}
    {go : Bits n → Transcript (User m)} (hit : (D.derivedView f B k x).probe i t = some (v,go))
    (z : Bits n) :
    ∃ y, go z = Public.visible ((D.derived f).game.run (B x) k (fun _ ↦ false) (x,y)) := by
  let I := D.publicInputs x
  let out := fun p ↦ f x p.op (D.rootOutput x p)
  have once : (D.derivedView f B k x).Once (fun _ ↦ True) := I.tree_once (B x) k out
  have eq : ∀ j < i, Function.update t i z j = t j :=
    fun j hj ↦ Function.update_of_ne hj.ne _ _
  have atZ := once.probe_spec i (Function.update t i z)
  rw [ReadTree.probe_prefix _ eq, hit, Function.update_self] at atZ
  obtain ⟨y,hy⟩ := Screen.realize (ReadTree.cut (i+1) (Function.update t i z))
    (I.tree_fresh out k (B x))
  refine ⟨y, ?_⟩
  rw [D.derived_tree]
  exact atZ.2.symm.trans hy

variable (ok : Checks m q) (use : Ω → Access m)

def exception (i : Slot q) : Set Ω :=
  {x | ∃ y, ¬ Protects ok (use x) k i
    (Public.visible ((D.derived f).game.run (B x) k (fun _ ↦ false) (x,y)))}

theorem witness (reads : ∀ x, Public.Reads (use x) (B x)) (i : Slot q) :
    Position.sensitive (D.derivedView f B k) (Residual.outside (ok i) k) i.val ⊆
      Prod.fst ⁻¹' exception D f B k ok use i := by
  rintro ⟨x,t⟩ ⟨go,hgo,z,w,hz,hw⟩
  have changed : go z ≠ go w := fun eq ↦ hw (eq ▸ hz)
  simp only [ReadTree.continuation] at hgo
  obtain ⟨⟨v,g⟩,hg,eq⟩ := Option.map_eq_some_iff.mp hgo
  change g = go at eq
  subst g
  have active := (D.publicInputs x).tree_active k
    (fun p ↦ f x p.op (D.rootOutput x p)) t (reads x) hg changed
  obtain ⟨u,c,enabled,all⟩ := active
  obtain ⟨y,run⟩ := realized D f B k x t i.val hg z
  refine ⟨y, ?_⟩
  change ¬ Protects ok (use x) k i _
  rw [← run]
  exact fun good ↦ Bool.false_ne_true (hz.2.symm.trans
    (good u c enabled (all z).1 (all z).2 hz.1))

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def Selective : Prop :=
  ∀ᵐ x ∂μ, ∀ i y, Protects ok (use x) k i
    (Public.visible ((D.derived f).game.run (B x) k (fun _ ↦ false) (x,y)))

theorem risk_le (reads : ∀ x, Public.Reads (use x) (B x)) :
    risk ok D f B k μ ≤ ∑ i, μ.real (exception D f B k ok use i) := by
  have fst : MeasurePreserving Prod.fst (law μ (uniform n)) μ := measurePreserving_fst
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (measureReal_mono (witness D f B k ok use reads i)).trans ?_
  exact le_of_eq (fst.measureReal_preimage
    (Set.to_countable (exception D f B k ok use i)).measurableSet.nullMeasurableSet)

theorem rest_zero (reads : ∀ x, Public.Reads (use x) (B x))
    (good : Selective D f B k ok use μ) : rest ok D f B k μ = 0 := by
  apply abs_nonpos_iff.mp
  apply (rest_le ok D f B k μ).trans
  apply (risk_le D f B k ok use μ reads).trans
  apply Finset.sum_nonpos
  intro i _
  have zero : μ (exception D f B k ok use i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact good.mono fun x hx ⟨y,bad⟩ ↦ bad (hx i y)
  rw [measureReal_def, zero, ENNReal.toReal_zero]

end Proofs.BeeKEM.Security.Live.Wide.Select.Focus
