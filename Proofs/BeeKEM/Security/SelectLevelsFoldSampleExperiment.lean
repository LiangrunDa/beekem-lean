module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Learning

open Prefix (Word word)

variable {B : Nat} {r : Transcript (User m)} {Ω : Type}

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Bool → Ω → Transcript (User m))
    (meas : ∀ b (u : Transcript (User m) → Prop), MeasurableSet {x | u (v b x)})
    (n : Nat) (hh : 0 < h) (k : Nat) (i : Slot q) (base : Fin B → Policy m q)
    (p : Transcript (User m) → Prop) (L : Nat)

include meas in
theorem measurable_record (y : Record m q) : MeasurableSet {x | observe v x = y} := by
  have eq : {x | observe v x = y} =
      ⋂ b, {x | (fun j : Slot q ↦ word (j.val+1) (v b x)) = y b} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h b ↦ congrFun h b,fun h ↦ funext h⟩
  rw [eq]
  exact MeasurableSet.iInter fun b ↦ meas b (fun t ↦ (fun j : Slot q ↦ word (j.val+1) t) = y b)

noncomputable def experiment : Scheme (slots q B L) (bits m q B L) where
  Space := Ω
  μ := μ
  Advice := Directory m q B L
  default := empty m q B L
  good := clear hh k i base p v n
  measurable D := (Empirical.measurable_either meas n (fail hh k i base p D)).compl
  Value := Record m q
  values := record_countable
  read := observe v
  fiber := measurable_record v meas
  Cell := Cell q B L
  size := cell_count q B L
  Note := Note m q B L
  bits := (note_count m q B L).le
  decode := decode
  compress := compress hh k i base p v n L

theorem risk_eq (D : Directory m q B L) :
    ENNReal.ofReal ((experiment μ v meas n hh k i base p L).risk D) =
      μ (Empirical.either v n (fail hh k i base p D)) := by
  change ENNReal.ofReal (μ.real (clear hh k i base p v n D)ᶜ) = _
  rw [clear,compl_compl,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

def records (v : Bool → Ω → Transcript (User m)) (n : Nat) (p : Transcript (User m) → Prop)
    (x : Fin N → Ω) (t : Transcript (User m)) := p t ∧ n ≠ 0 ∧ ∃ l b, v b (x l) = t

theorem common_iff (x : Fin N → Ω) :
    x ∈ (experiment μ v meas n hh k i base p L).common N ↔
      Prefix.Directory hh k i base (records v n p x) L := by
  refine ((experiment μ v meas n hh k i base p L).mem_common (N := N) x).trans ?_
  change (∃ D : Directory m q B L, ∀ l, x l ∈ clear hh k i base p v n D) ↔ _
  constructor
  · rintro ⟨D,all⟩
    refine ⟨D.val,D.property,?_⟩
    rintro _ ⟨yes,pos,l,b,rfl⟩
    by_contra no
    exact all l ⟨pos,b,yes,no⟩
  rintro ⟨D,small,ok⟩
  refine ⟨⟨D,small⟩,?_⟩
  rintro l ⟨pos,b,yes,no⟩
  exact no (ok _ ⟨yes,pos,l,b,rfl⟩)

theorem groups_iff (real : Prefix.Real hh k i p) (x : Fin N → Ω) :
    x ∈ (experiment μ v meas n hh k i base p L).common N ↔
      Prefix.Groups hh k i base (records v n p x) L :=
  (common_iff μ v meas n hh k i base p L x).trans
    (Prefix.groups_iff (fun t c ↦ real t c.1)).symm

end Learning

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
