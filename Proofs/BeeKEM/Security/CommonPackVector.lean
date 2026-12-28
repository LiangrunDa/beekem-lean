module

public import Proofs.BeeKEM.Security.CommonPackMask
public import Proofs.BeeKEM.Security.CommonMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

variable {m q k M B : Nat}

namespace ScanRows

def group (r : Fin (B*2^(q+1))) : Fin B :=
  (finProdFinEquiv.symm r : Fin B × Fin (2^(q+1))).1

def row (r : Fin (B*2^(q+1))) : Slot q → Bool :=
  Search.rowBits q (finProdFinEquiv.symm r : Fin B × Fin (2^(q+1))).2

def index (i : Fin B) (a : Slot q → Bool) : Fin (B*2^(q+1)) :=
  finProdFinEquiv (i,(Search.rowBits q).symm a)

theorem group_index (i : Fin B) (a : Slot q → Bool) : group (index i a) = i := by
  simp [group,index]

theorem row_index (i : Fin B) (a : Slot q → Bool) : row (index i a) = a := by
  simp [row,index]

theorem index_group_row (r : Fin (B*2^(q+1))) : index (group r) (row r) = r := by
  simp only [index,group,row,Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]

end ScanRows

structure RowPlan (m q B : Nat) where
  initial : Fin B → User m → Bool
  decisions : Fin B → Transcript (User m) → Slot q → Bool

namespace RowPlan

open ScanRows (group row index)

variable (D : RowPlan m q B)

def mask (r : Fin (B*2^(q+1))) : Mask m q := ⟨D.initial (group r),row r⟩

def selected (i : Fin B) (t : Transcript (User m)) : Mask m q :=
  ⟨D.initial i,D.decisions i t⟩

def label (i : Fin B) (t : Transcript (User m)) : Fin (B*2^(q+1)) :=
  index i (D.decisions i t)

theorem group_label (i : Fin B) (t : Transcript (User m)) : group (D.label i t) = i :=
  ScanRows.group_index _ _

theorem mask_label (i : Fin B) (t : Transcript (User m)) :
    D.mask (D.label i t) = D.selected i t := by
  simp only [mask,label,ScanRows.group_index,ScanRows.row_index,selected]

def elect (take : Transcript (User m) → Fin B → Bool) (t : Transcript (User m))
    (r : Fin (B*2^(q+1))) : Bool :=
  take t (group r) && decide (r = D.label (group r) t)

theorem elect_iff (take : Transcript (User m) → Fin B → Bool) (t : Transcript (User m))
    (r : Fin (B*2^(q+1))) :
    D.elect take t r = true ↔ take t (group r) = true ∧ row r = D.decisions (group r) t := by
  rw [elect,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ (congrArg row h).trans (ScanRows.row_index ..),fun h ↦ by
      rw [label,← h,ScanRows.index_group_row]⟩

theorem count (take : Transcript (User m) → Fin B → Bool) (t : Transcript (User m)) :
    (Finset.univ.filter fun r ↦ D.elect take t r).card =
      (Finset.univ.filter fun i ↦ take t i).card := by
  apply Finset.card_bij (fun r _ ↦ group r)
  · exact fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((D.elect_iff ..).mp (Finset.mem_filter.mp h).2).1⟩
  · intro a ha b hb eq
    have ha' := ((D.elect_iff ..).mp (Finset.mem_filter.mp ha).2).2
    have hb' := ((D.elect_iff ..).mp (Finset.mem_filter.mp hb).2).2
    exact (ScanRows.index_group_row a).symm.trans
      ((congrArg₂ index eq (ha'.trans ((congrArg (fun i ↦ D.decisions i t) eq).trans hb'.symm))).trans
        (ScanRows.index_group_row b))
  · intro i hi
    refine ⟨D.label i t,?_,D.group_label i t⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simp [elect,group_label,(Finset.mem_filter.mp hi).2]⟩

def design (ok : Residual.Rule m) (take : Transcript (User m) → Fin B → Bool)
    (size : ∀ t, Game.Accept k true t → ok t = true →
      (Finset.univ.filter fun i ↦ take t i).card = M) : Design m q k (B*2^(q+1)) M where
  ok := ok
  choose := D.elect take
  mask := D.mask
  count t pass valid := (D.count take t).trans (size t pass valid)

variable (k : Nat) (use : Access m) (pick : Transcript (User m) → Fin B)

def one : Design m q k (B*2^(q+1)) 1 :=
  D.design (fun t ↦ fits use k t (D.selected (pick t) t))
    (fun t i ↦ decide (i = pick t)) (by
      intro t _ _
      have eq : Finset.univ.filter (fun i ↦ decide (i = pick t)) = {pick t} := by
        ext i
        simp
      rw [eq,Finset.card_singleton])

theorem one_iff (t : Transcript (User m)) (r : Fin (B*2^(q+1))) :
    (D.one k use pick).choose t r = true ↔ r = D.label (pick t) t := by
  change (decide (group r = pick t) && decide (r = D.label (group r) t)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    exact e.trans (congrArg (fun i ↦ D.label i t) h)
  · rintro rfl
    simp [group_label]

theorem one_sound : Sound (D.one k use pick) (fun a c ↦ use a c = true) := by
  have valid (r) (t) (yes : (cell (D.one k use pick) r).Accept t) :
      ValidMask use k t ((D.one k use pick).mask r) := by
    obtain ⟨⟨_,ok⟩,choose⟩ := (cell_iff _ _ _).mp yes
    change ValidMask use k t (D.mask r)
    rw [(D.one_iff k use pick t r).mp choose,D.mask_label]
    exact (fits_iff ..).mp ok
  exact ⟨fun r t yes i a c read asked up ↦ (valid r t yes).1 i ⟨⟨a,c,read,asked⟩,a,up⟩,
    fun r t _ yes ↦ (valid r t yes).2⟩

end RowPlan
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
