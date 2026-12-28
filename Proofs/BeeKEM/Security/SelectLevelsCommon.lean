module

public import Proofs.BeeKEM.Security.SelectLevelsProfileReal
public import Proofs.BeeKEM.Security.SelectLevelsProfilePaths

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Evidence

variable {M : Profile m q} {C : Set (Evidence m q h)}

theorem full_keep (E : Evidence m q h) (i : Slot q) (hit : E.full i = true) :
    E.optimal.keep i = h := by
  have deep : (E.inputs i).length < E.optimal.keep i := by
    simpa only [full, feasible, decide_eq_true_eq] using hit
  have ok := E.optimal_valid.2 i
  have high : E.Allows i E.optimal h := by
    refine ⟨fun _ ↦ ok.1 (Nat.zero_lt_of_lt deep), ?_⟩
    intro l ps get _
    have present := (List.getElem?_eq_some_iff.mp get).choose
    exact ok.2 l ps get (by omega)
  exact le_antisymm (E.optimal_le i)
    ((le_limit high le_rfl).trans_eq (E.optimal_eq i).symm)

def trim (h : Nat) (i : Slot q) (M : Profile m q) : Profile m q :=
  ⟨M.initial,fun j ↦ if j ≤ i then min (M.keep j) h else 0⟩

theorem trim_bound (h : Nat) (i : Slot q) (M : Profile m q) (j : Slot q) :
    (trim h i M).keep j ≤ h := by
  simp only [trim]
  split
  · exact min_le_right _ _
  · exact Nat.zero_le _

theorem Valid.trim {E : Evidence m q h} (ok : E.Valid M) (i : Slot q) :
    E.Valid (Evidence.trim h i M) := by
  refine ⟨ok.1,fun j ↦ ?_⟩
  simp only [Evidence.trim]
  split
  · rename_i le
    refine (ok.2 j).mono (min_le_left _ _) (n := j.val) ⟨fun _ ↦ id,?_⟩ le_rfl
    intro a lt
    exact le_of_eq (ite_eq_left ((show a < j from lt).le.trans le)).symm
  · exact ⟨fun pos ↦ (Nat.lt_irrefl _ pos).elim,fun _ _ _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩

noncomputable def demands (C : Set (Evidence m q h)) (j : Slot q) (l : Nat) :
    Finset (Finset (Address m q h)) := by
  classical
  exact Finset.univ.filter fun s ↦ ∃ E ∈ C, ∃ ps, (E.inputs j)[l]? = some ps ∧ s ∈ ps

theorem mem_demands {j : Slot q} {l : Nat} {s : Finset (Address m q h)} :
    s ∈ demands C j l ↔ ∃ E ∈ C, ∃ ps, (E.inputs j)[l]? = some ps ∧ s ∈ ps := by
  classical
  simp only [demands, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def gather (C : Set (Evidence m q h)) : Evidence m q h := by
  classical
  exact {
    initial := fun x ↦ decide (∀ E ∈ C, E.initial x = true)
    row := fun j ↦ decide (∀ E ∈ C, E.row j = true)
    inputs := fun j ↦ List.ofFn fun l : Fin (h-1) ↦ (demands C j l.val).toList }

theorem gather_length (j : Slot q) : ((gather C).inputs j).length = h-1 := by
  simp only [gather, List.length_ofFn]

theorem gather_get (j : Slot q) {l : Nat} (lt : l < h-1) :
    ((gather C).inputs j)[l]? = some (demands C j l).toList := by
  have inRange : l < ((gather C).inputs j).length := by rwa [gather_length]
  rw [List.getElem?_eq_getElem inRange]
  simp only [gather, List.getElem_ofFn]

theorem gather_valid (bounded : ∀ j, M.keep j ≤ h) :
    (gather C).Valid M ↔ ∀ E ∈ C, E.Valid M := by
  classical
  constructor
  · intro ok E mem
    refine ⟨fun x hit ↦ ?_,fun j ↦ ⟨fun pos ↦ ?_,?_⟩⟩
    · exact of_decide_eq_true (ok.1 x hit) E mem
    · exact of_decide_eq_true ((ok.2 j).1 pos) E mem
    intro l ps found active s hs
    have low : l < h-1 := by have := bounded j; omega
    exact (ok.2 j).2 l _ (gather_get j low) active s
      (Finset.mem_toList.mpr (mem_demands.mpr ⟨E,mem,ps,found,hs⟩))
  intro all
  refine ⟨fun x hit ↦ decide_eq_true fun E mem ↦ (all E mem).1 x hit,
    fun j ↦ ⟨fun pos ↦ decide_eq_true fun E mem ↦ ((all E mem).2 j).1 pos,?_⟩⟩
  intro l ps found active s hs
  have low : l < h-1 := by have := bounded j; omega
  obtain rfl := Option.some.inj (found.symm.trans (gather_get j low))
  obtain ⟨E,mem,xs,get,inList⟩ := mem_demands.mp (Finset.mem_toList.mp hs)
  exact ((all E mem).2 j).2 l xs get active s inList

theorem common_iff (hh : 0 < h) (i : Slot q) :
    (gather C).Derives i (h-1) ↔
      ∃ M : Profile m q, h ≤ M.keep i ∧ ∀ E ∈ C, E.Valid M := by
  rw [derives_iff]
  constructor
  · intro hit
    have full : (gather C).full i = true := by rw [Evidence.full, gather_length]; exact hit
    exact ⟨_, (full_keep _ _ full).ge, (gather_valid (gather C).optimal_le).mp
      (gather C).optimal_valid⟩
  rintro ⟨M, deep, good⟩
  refine (feasible_iff (show h-1 < h by omega)).mpr ⟨trim h i M, ?_, ?_⟩
  · exact (gather_valid (trim_bound h i M)).mpr fun E mem ↦ (good E mem).trim i
  simp only [trim, le_refl, ↓reduceIte, min_eq_right deep]
  omega

end Evidence

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
