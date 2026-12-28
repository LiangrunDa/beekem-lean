module

public import Proofs.BeeKEM.PPT.Frontier.IntakeCount

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

open RandomBits (Program)
open Lottery.AddressSampler (finite finite_preserving)
open Phase.Learning.Meter (Generator)
open Fold (bit)
open Flex.Machine (Address)

variable {Ω I J A X Y : Type}
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    [Fintype I] [Fintype J]

variable {R : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

def Merges (G : Generator X) (H : Generator R)
    (F : I → X → A) (B : J → R → A) (eval : Bool → A → Y → Bool) : Prop :=
  ∃ e : I → Fin H.width ≃ Fin G.width, ∀ p y,
    ∑ d, (bit (eval true (F d (G.get (e d p))) y) - bit (eval false (F d (G.get (e d p))) y)) =
    ∑ j, (bit (eval true (B j (H.get p)) y) - bit (eval false (B j (H.get p)) y))

omit [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
theorem merges_of {G : Generator X} {H : Generator R}
    {F : I → X → A} {B : J → R → A} {eval : Bool → A → Y → Bool}
    (p : I → R → X) (e : I → Fin H.width ≃ Fin G.width)
    (ok : ∀ d w, G.get (e d w) = p d (H.get w))
    (eq : ∀ t y,
      ∑ d, (bit (eval true (F d (p d t)) y) - bit (eval false (F d (p d t)) y)) =
      ∑ j, (bit (eval true (B j t) y) - bit (eval false (B j t) y))) :
    Merges G H F B eval := by
  refine ⟨e,fun w y ↦ ?_⟩
  simp_rw [ok]
  exact eq (H.get w) y

theorem Merges.bound {G : Generator X} {H : Generator R}
    {F : I → X → A} {B : J → R → A} {eval : Bool → A → Y → Bool}
    (merged : Merges G H F B eval)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] (law : G.Law μ) :
    |∑ d, signed (μ.prod ν) (fun b x ↦ eval b (F d x.1) x.2)| ≤
      ∑ j, 2 * (RandomBits.compile H (B j)).gap ν eval := by
  obtain ⟨e,eq⟩ := merged
  let p (d : I) := Prod.map (G.get ∘ e d) (id : Y → Y)
  let α := finite (Fin H.width)
  have keep (d : I) : MeasurePreserving (p d) (α.prod ν) (μ.prod ν) :=
    (law.comp (finite_preserving (e d))).prod (MeasurePreserving.id ν)
  let g (j : J) (b : Bool) (x : Fin H.width × Y) := eval b (B j (H.get x.1)) x.2
  rw [regroup (α.prod ν) (μ.prod ν) (fun d b x ↦ eval b (F d x.1) x.2) g p keep (fun x ↦ eq x.1 x.2)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  let H' : Generator (Fin H.width) := ⟨H.width,H.pos,fun i ↦ ⟨i,1⟩⟩
  have idLaw : H'.Law α := MeasurePreserving.id α
  have le := RandomBits.gap_bound H' (B j ∘ H.get) α ν idLaw eval
  have same : ∀ t, ((RandomBits.compile H' (B j ∘ H.get)).read t).value =
      ((RandomBits.compile H (B j)).read t).value := by
    intro t
    exact (RandomBits.value H' (B j ∘ H.get) t).trans (RandomBits.value H (B j) t).symm
  have agree (b : Bool) : (RandomBits.compile H' (B j ∘ H.get)).run (eval b) =
      (RandomBits.compile H (B j)).run (eval b) := by
    funext x
    simp only [Program.run,same]
  simp only [Program.gap,agree] at le
  exact le

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
