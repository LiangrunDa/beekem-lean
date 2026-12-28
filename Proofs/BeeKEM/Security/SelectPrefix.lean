module

public import Proofs.BeeKEM.Security.SelectMachine
public import Proofs.BeeKEM.Security.SelectCoinsExtract
public import Proofs.BeeKEM.Security.GeneralGateFlow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def prefixPatch (pk : P.PK) (d : Nat) (f : Fin h → Version P) : Patch P :=
  ⟨pk, ((List.ofFn f).take d).reverse⟩

theorem prefix_pass {check : Nat → P.PK → Bool} {op : Nat} {pk : P.PK}
    {d : Nat} {f : Fin h → Version P} :
    Gate.Pass check op (prefixPatch pk d f) ↔
      ∀ l : Fin h, l.val < d → ∀ p ∈ (f l).boxes.map Prod.fst, check op p = true := by
  simp only [Gate.Pass, prefixPatch, List.mem_reverse, List.mem_take_iff_getElem]
  constructor
  · intro ok l lt
    apply ok (f l)
    refine ⟨l.val, ?_, ?_⟩
    · rw [List.length_ofFn]
      exact lt_min lt l.isLt
    · rw [List.getElem_ofFn]
  · rintro ok _ ⟨j, hj, rfl⟩
    rw [List.getElem_ofFn]
    exact ok _ (lt_min_iff.mp hj).1

theorem compare_prefix {check : Nat → P.PK → Bool} {op : Nat} {pk : P.PK}
    {d : Nat} {f g : Fin h → Version P}
    (keys : ∀ l : Fin h, l.val < d → (f l).boxes.map Prod.fst = (g l).boxes.map Prod.fst)
    (agree : ∀ l : Fin h, l.val < d →
      (∀ p ∈ (f l).boxes.map Prod.fst, check op p = true) → f l = g l) :
    (Gate.Pass check op (prefixPatch pk d f) → prefixPatch pk d f = prefixPatch pk d g) ∧
    (¬ Gate.Pass check op (prefixPatch pk d f) → ¬ Gate.Pass check op (prefixPatch pk d g)) := by
  simp only [prefix_pass]
  refine ⟨fun ok ↦ ?_, fun bad good ↦ bad (fun l lt ↦ by rw [keys l lt]; exact good l lt)⟩
  unfold prefixPatch
  congr 2
  apply List.ext_getElem
  · simp
  intro j hj hk
  have lt : j < d := by
    rw [List.length_take] at hj
    exact (lt_min_iff.mp hj).1
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  exact agree _ lt (ok _ lt)

variable (M : Mask m q) (hh : 0 < h) (x : Draw P m q h) (fill : P.SK) (i : Slot q)
    (ps : List P.PK) (l : Fin h)

def actual :=
  Batch.Pool.extract (ps.map (recipient i (table x))) (Wide.bulk fill (recoinAll M.allow x) 0 i l)

def offered := project M hh i (table x) ps (bulk M fill x 0 i l)

theorem actual_keys (mem : ∀ p ∈ ps, p ∈ List.ofFn (prior i (table x))) :
    (actual M x fill i ps l).boxes.map Prod.fst = ps := by
  simp only [actual, Wide.bulk, extract_emit, recoinAll_table,
    List.map_map, Function.comp_def]
  exact (List.map_congr_left (g := id) fun p hp ↦ recipient_eq i (table x) (mem p hp)).trans (List.map_id _)

theorem offered_keys : (offered M hh x fill i ps l).boxes.map Prod.fst = ps := by
  simp only [offered, bulk, project_apply, List.map_map, Function.comp_def]
  exact List.map_id ps

theorem act_eq (mem : ∀ p ∈ ps, p ∈ List.ofFn (prior i (table x)))
    (ok : ∀ p ∈ ps, eligible M i (table x) p = true) :
    actual M x fill i ps l = offered M hh x fill i ps l := by
  unfold actual offered
  rw [extract_recoinAll i M.allow x fill l ps mem]
  simp only [bulk, Wide.bulk, Nat.not_lt_zero, false_and, ↓reduceIte]
  exact (selected M hh i _ ps fill _ _ 0 l ok).symm

end Proofs.BeeKEM.Security.Live.Wide.Select
