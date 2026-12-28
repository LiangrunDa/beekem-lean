module

public import Proofs.BeeKEM.PPT.Frontier.IntakeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels.Online
open Adaptive (Policy)

variable {P : Suite} {n m q h : Nat} {I : Type}

private theorem initial_eq (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (j : Wide.Slot q) (ps : Wide.Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (vs : Fin h → Version P) (out : Fin h → Bits n) (M : Levels.Profile m q) :
    (driver hh g fill pad j ps w aux vs out M).input.initial = view M.initial ps w.1.1.1 := by
  funext u
  change Levels.rebuild M j w.1.1.1 ps vs (Wide.init u) = _
  simp only [Levels.rebuild, Levels.fromSlot, Wide.init, Levels.Profile.mark, view, initial]
  by_cases hit : M.initial u = true <;> simp [hit, Wide.use]

private theorem output_congr (C : Policy m q) (depth : Nat) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (pad : Bits n)
    (i j : Wide.Slot q) (b : Bool) (ps : Wide.Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (B D : Player P n m)
    (vs : Fin h → Version P) (out : Fin h → Bits n)
    (same : B (.inl (.ready (view C.initial ps w.1.1.1))) =
      D (.inl (.ready (view C.initial ps w.1.1.1)))) :
    Adaptive.output C depth test hh g fill k pad i j b ps w aux B vs out =
      Adaptive.output C depth test hh g fill k pad i j b ps w aux D vs out := by
  have inj : Function.Injective Fold.bit := by
    intro x y
    cases x <;> cases y <;> simp [Fold.bit]
  apply inj
  rw [Adaptive.output_sum, Adaptive.output_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fold.output_sum, Fold.output_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [observe_record, record_run, initial_eq]
  change B (.inl (.ready (view c.profile.initial ps w.1.1.1))) =
    D (.inl (.ready (view c.profile.initial ps w.1.1.1))) at same
  rw [same]

theorem observe_eq [DecidableEq I] (f : Selector P m q I) (d : I) (C : Policy m q)
    (depth : Nat) (test : Transcript (User m) → Bool) (hh : 0 < h) (fill : P.SK) (k : Nat)
    (pad : Bits n) (i j : Wide.Slot q) (b : Bool) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pos : ∀ t, test t = true → t.guess = true)
    (ps : Wide.Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (out : Fin h → P.DK) :
    (Adaptive.flex C depth test hh fill k pad i j b (restrict f d A) enc).observe ps w aux vs out =
      if f (Function.update (Derived.tags w.1.1.1) j aux) (view C.initial ps w.1.1.1) = d then
        (Adaptive.flex C depth test hh fill k pad i j b A enc).observe ps w aux vs out
      else false := by
  simp only [Adaptive.flex]
  split
  · rename_i hit
    apply output_congr
    exact ite_eq_left hit
  rename_i miss
  refine (output_congr C depth test hh (Select.derived enc) fill k pad i j b ps w aux
    _ (fun _ ↦ .stop false) vs (enc ∘ out) (ite_eq_right miss)).trans ?_
  apply Bool.eq_false_iff.mpr
  intro hit
  have ballot := (Bool.and_eq_true_iff.mp hit).2
  exact Bool.false_ne_true (pos _ (Bool.and_eq_true_iff.mp ballot).2)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
