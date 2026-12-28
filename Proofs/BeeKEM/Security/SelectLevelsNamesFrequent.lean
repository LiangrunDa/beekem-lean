module

public import Proofs.BeeKEM.Security.SelectLevelsNamesDirect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Shapes

open History (Catalog Label Decoder Resolves)
open Attention (eligible serves noEdit pending_iff)
open Names (Form FitsEntry untouched mandatory)
open LeafChoice (blocked)

variable {d : Target.Selectors m q} {z k : Nat}

open Attention (Law mass)
open History (common omitted Typical)
open Concentration

variable {W : Law m} {b : Nat × Nat}

def cheap (d : Target.Selectors m q) (c : Nat) : PublicEvent m :=
  fun z k t ↦ cost d z k t ≤ z^c

def priced (W : Law m) (d : Target.Selectors m q) :=
  ∀ a, ∃ c, Accuracy a (mass q W (omitted (Attention.eligible d) (cheap d c)))

def Frequent (W : Law m) (d : Target.Selectors m q) :=
  Typical q W (Attention.eligible d) (tag d) ∧ priced W d

def covered (W : Law m) (d : Target.Selectors m q) (b : Nat × Nat) : PublicEvent m :=
  fun z k t ↦ common W (tag d) b.1 z k t ∧ cheap d b.2 z k t

def outside (W : Law m) (d : Target.Selectors m q) (b : Nat × Nat) :=
  omitted (Attention.eligible d) (covered W d b)

theorem frequent_iff :
    Frequent W d ↔ ∀ a, ∃ b, Accuracy a (mass q W (outside W d b)) := by
  constructor
  · rintro ⟨labels,rate⟩ a
    obtain ⟨j,one⟩ := labels.frequent (a+1)
    obtain ⟨c,two⟩ := rate (a+1)
    refine ⟨(j,c),(one.add two).mono fun z k _ ↦ ?_⟩
    let l := clipped q z k
    refine ((W z l).mono ?_).trans ((W z l).union_le
      (omitted (Attention.eligible d) (common W (tag d) j) z l)
      (omitted (Attention.eligible d) (cheap d c) z l))
    intro t bad
    by_cases hit : common W (tag d) j z l t
    · exact .inr ⟨bad.1,fun low ↦ bad.2 ⟨hit,low⟩⟩
    exact .inl ⟨bad.1,hit⟩
  intro all
  refine ⟨History.typical_iff.mpr fun a ↦ ?_,fun a ↦ ?_⟩
  · obtain ⟨b,few⟩ := all a
    exact ⟨b.1,few.mono (Attention.mass_mono fun _ _ _ _ _ x ↦
      ⟨x.1,fun good ↦ x.2 good.1⟩)⟩
  obtain ⟨b,few⟩ := all a
  exact ⟨b.2,few.mono (Attention.mass_mono fun _ _ _ _ _ x ↦ ⟨x.1,fun good ↦ x.2 good.2⟩)⟩

noncomputable def chosen (pm : PolyBound m) (W : Law m) (d : Target.Selectors m q)
    (b : Nat × Nat) :=
  book pm (show PolyBound (fun z ↦ z^b.2) from ⟨b.2,0,fun _ _ ↦ le_rfl⟩)
    (History.catalog_of_heavy W (tag d) b.1).choose

theorem chosen_width (pm : PolyBound m) (W : Law m) (d : Target.Selectors m q)
    (b : Nat × Nat) (z : Nat) :
    (chosen pm W d b).width z = 2 * z^b.1 * Separator.width (m z) (z^b.2) := by
  simp only [chosen,book,(History.catalog_of_heavy W (tag d) b.1).choose_spec.1]

theorem chosen_sub (pm : PolyBound m) {t : Transcript (User (m z))}
    (miss : Attention.missed d (plans d (chosen pm W d b)) z k t) : outside W d b z k t := by
  refine ⟨miss.1,fun ok ↦ ?_⟩
  have mem := (History.catalog_of_heavy W (tag d) b.1).choose_spec.2.symm ▸ ok.1
  obtain ⟨j,yes⟩ := select pm
    (show PolyBound (fun z ↦ z^b.2) from ⟨b.2,0,fun _ _ ↦ le_rfl⟩) miss.1 mem ok.2
  exact miss.2 j yes

theorem Frequent.detectable (ok : Frequent W d) (pm : PolyBound m) :
    Attention.Detectable W d := by
  apply Attention.detectable_iff.mpr
  intro a
  obtain ⟨b,few⟩ := frequent_iff.mp ok a
  exact ⟨plans d (chosen pm W d b),few.mono (Attention.mass_mono fun _ _ _ _ _ ↦ chosen_sub pm)⟩

theorem chosen_between (pm : PolyBound m) (W : Law m) (d : Target.Selectors m q) (b : Nat × Nat) :
    BetweenEvents q (overdue d) ((plans d (chosen pm W d b)).pending noEdit d) (outside W d b) := by
  intro z k pos le t run
  have eq := pending_iff (plans d (chosen pm W d b)) d z k pos le t run
  exact ⟨fun late ↦ eq.mpr (.inl late),fun missed ↦ (eq.mp missed).imp_right (chosen_sub pm)⟩

end Shapes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
