module

public import Proofs.BeeKEM.Security.SelectLevelsRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q) (hh : 0 < h) (K : Keys P) (fill : P.SK)
    (i : Slot q) (x : Sample P n m q h) (start cut : Nat)

def payload (s : Slot q) (tab : Table P m q h) (side : Draw P m q h)
    (a : Batch.Pair P) (reg : Index m q h → P.PK) (c : Cells P m q h) (cut : Nat)
    (l : Fin h) (p : P.PK) : P.CT :=
  let r := route M hh s tab l p
  if l.val < M.keep s ∧ M.mark ((code m q h).symm r) = false then
    localBox tab side s l r
  else ciphertext fill a c cut l r (reg r)

theorem emit_box (a : Batch.Pair P) (reg : Index m q h → P.PK) (c : Cells P m q h)
    (l : Fin h) (r : Index m q h) :
    (emit fill a reg c cut l).boxes[r.val]? =
      some (reg r, ciphertext fill a c cut l r (reg r)) := by
  have par : parent a (Batch.Pool.place fill reg c) l = parentAt a c l := by
    unfold parent parentAt
    split <;> rfl
  unfold emit frames
  rw [par]
  by_cases lt : l.val < cut <;>
    simp only [lt,↓reduceIte,frame,Batch.Pool.box_pack,Batch.view,Batch.Pool.place,
      Batch.encrypt,Batch.derived,Bool.false_eq_true,ciphertext]

theorem project_emit (s : Slot q) (tab : Table P m q h) (side : Draw P m q h)
    (a : Batch.Pair P) (reg : Index m q h → P.PK) (c : Cells P m q h)
    (l : Fin h) (ps : List P.PK) :
    project M hh s tab side l ps (emit fill a reg c cut l) =
      ⟨(parentAt a c l).1,(c l).1.1,ps.map fun p ↦
        (p,payload M hh fill s tab side a reg c cut l p)⟩ := by
  have par : parent a (Batch.Pool.place fill reg c) l = parentAt a c l := by
    unfold parent parentAt
    split <;> rfl
  simp only [project,Version.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · unfold emit frames
    rw [par]
    split <;> rfl
  · unfold emit frames
    split <;> rfl
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p _
  simp only [projectBox,emit_box,payload]
  split <;> rfl

local notation "v" => world M K i x
local notation "tab" => table (v)

theorem next_eq (s : Slot q) (l : Fin h)
    (edge : M.keep s ≤ l.val+1 ∨ i < s) :
    parentAt (root x.1.1.2.1.1 s) (cells (tab) x.1.1.2.1.1 s) l =
      parentAt (root (v) s) (cells (tab) (v) s) l := by
  rw [root_eq]
  unfold parentAt
  split
  · rename_i bound
    simp only [cells]
    rcases edge with off|later
    · rw [name_off M K i x (l := ⟨_,bound⟩) off]
    rw [name_later M K i x later]
  rfl

theorem local_eq (s : Slot q) (l : Fin h) (p : P.PK)
    (off : M.mark ((code m q h).symm (route M hh s (tab) l p)) = false) :
    localBox (tab) x.1.1.2.1.1 s l (route M hh s (tab) l p) =
      localBox (tab) (v) s l (route M hh s (tab) l p) := by
  have edge : M.keep s ≤ l.val+1 := not_lt.mp fun active ↦
    Bool.false_ne_true (off.symm.trans ((routed M hh s (tab) l p).2 active))
  have quiet : shared M s l (route M hh s (tab) l p) = false := by simp [shared,off]
  simp only [localBox,next_eq M K i x s l (.inl edge),name_keep M K i x off,
    private_eq M K i x quiet]

def current (M : Profile m q) (i : Slot q) (x : Sample P n m q h) : Cells P m q h :=
  fun l ↦ if l.val < M.keep i then x.1.2 l else cells (table x.1.1.2.1.1) x.1.1.2.1.1 i l

theorem current_key (l : Fin h) :
    (current M i x l).1 = (cells (tab) (v) i l).1 := by
  simp only [current,cells,table]
  split
  · rename_i on
    rw [name_now M K i x l on]
  rename_i off
  rw [name_off M K i x (not_lt.mp off)]

theorem current_parent (l : Fin h) :
    parentAt (root x.1.1.2.1.1 i) (current M i x) l =
      parentAt (root (v) i) (cells (tab) (v) i) l := by
  rw [root_eq]
  unfold parentAt
  split
  · exact current_key M K i x _
  rfl

theorem pivot_payload (l : Fin h) (on : l.val < M.keep i) (p : P.PK) :
    payload M hh fill i (tab) x.1.1.2.1.1 (root x.1.1.2.1.1 i) x.2
        (current M i x) cut l p =
      payload M hh fill i (tab) (v) (root (v) i) (allKeys (tab))
        (cells (tab) (v) i) cut l p := by
  unfold payload
  dsimp only
  split
  · rename_i local'
    exact local_eq M hh K i x i l p local'.2
  rename_i marked
  let r := route M hh i (tab) l p
  have yes : M.mark ((code m q h).symm r) = true :=
    Bool.eq_true_of_not_eq_false fun e ↦ marked ⟨on,e⟩
  have pool : x.2 r = allKeys (tab) r := by
    change _ = table (v) ((code m q h).symm r)
    rw [name_old M K i x (routed M hh i (tab) l p).1 yes,Equiv.apply_symm_apply]
  have coins : (cells (tab) (v) i l).2.2 r = (x.1.2 l).2.2 r :=
    shared_eq M K i x (s := i) (l := l) (r := r) (by simp [shared,on,yes]) rfl
  have key : (cells (tab) (v) i l).2.1 = (x.1.2 l).2.1 := by
    simp only [cells,row_now,mixRow]
  unfold ciphertext
  rw [pool,coins,key,current_parent M K i x,current_key M K i x]
  simp only [current,ite_eq_left on,r]

theorem pivot_layer (l : Fin h) (on : l.val < M.keep i) (ps : List P.PK) :
    project M hh i (tab) x.1.1.2.1.1 l ps (given M fill i x cut l) =
      project M hh i (tab) (v) l ps
        (emit fill (root (v) i) (allKeys (tab)) (cells (tab) (v) i) cut l) := by
  change project M hh i (tab) x.1.1.2.1.1 l ps
    (emit fill (root x.1.1.2.1.1 i) x.2 (current M i x) cut l) = _
  rw [project_emit,project_emit,current_parent M K i x,current_key M K i x]
  congr 1
  exact List.map_congr_left fun p _ ↦ congrArg (Prod.mk p) (pivot_payload M hh K fill i x cut l on p)

theorem full_parent (s : Slot q) (l : Fin h) :
    (parentAt (root x.1.1.2.1.1 s) (cells (tab) x.1.1.2.1.1 s) l).1 =
      (parentAt (root (v) s) (cells (tab) (v) s) l).1 := by
  rw [root_eq]
  unfold parentAt
  split <;> rfl

theorem off_layer {s : Slot q} {l : Fin h} (later : M.keep s ≤ l.val ∨ i < s)
    (r : Index m q h) :
    ciphertext fill (root x.1.1.2.1.1 s) (cells (tab) x.1.1.2.1.1 s) 0 l r (allKeys (tab) r) =
      ciphertext fill (root (v) s) (cells (tab) (v) s) 0 l r (allKeys (tab) r) := by
  have upper := later.imp_left Nat.le_succ_of_le
  unfold ciphertext
  rw [next_eq M K i x s l upper]
  simp only [Nat.not_lt_zero,↓reduceIte,cells]
  rcases later with off|gt
  · rw [name_off M K i x off,private_eq M K i x (s := s) (l := l) (r := r)
      (by simp [shared,not_lt.mpr off])]
  rw [name_later M K i x gt,row_else M K i x gt.ne']

theorem local_payload (s : Slot q) (l : Fin h) (p : P.PK)
    (range : i.val ≤ start ∧ start ≤ i.val+1)
    (outside : ¬(s = i ∧ l.val < M.keep i)) :
    payload M hh fill s (tab) x.1.1.2.1.1 (root x.1.1.2.1.1 s) (allKeys (tab))
        (cells (tab) x.1.1.2.1.1 s) (if s.val < i.val then min h (M.keep s) else 0) l p =
      payload M hh fill s (tab) (v) (root (v) s) (allKeys (tab))
        (cells (tab) (v) s) (if s.val < start then min h (M.keep s) else 0) l p := by
  unfold payload
  dsimp only
  split
  · rename_i local'
    exact local_eq M hh K i x s l p local'.2
  let r := route M hh s (tab) l p
  by_cases active : s.val < i.val ∧ l.val < M.keep s
  · have lt := lt_min l.isLt active.2
    have ne : s ≠ i := (show s < i from active.1).ne
    simp only [ciphertext,active.1,active.1.trans_le range.1,lt,↓reduceIte,cells,
      row_else M K i x ne]
  have no : ¬(s.val < start ∧ l.val < M.keep s) := by
    rintro ⟨lt,lit⟩
    have a : s.val ≠ i.val := fun eq ↦ outside ⟨Fin.ext eq,by rw [← Fin.ext eq];exact lit⟩
    exact active ⟨by omega,lit⟩
  have later : M.keep s ≤ l.val ∨ i < s := by
    apply or_iff_not_imp_left.mpr
    intro on
    have e : s ≠ i := by rintro rfl; exact outside ⟨rfl,not_le.mp on⟩
    exact lt_of_le_of_ne (le_of_not_gt fun lt ↦ active ⟨lt,not_le.mp on⟩) e.symm
  have outside1 : ¬ l.val < (if s.val < i.val then min h (M.keep s) else 0) := by
    split <;> omega
  have outside2 : ¬ l.val < (if s.val < start then min h (M.keep s) else 0) := by
    split <;> omega
  simpa only [ciphertext,Nat.not_lt_zero,outside1,outside2,↓reduceIte] using
    (off_layer M K fill i x (l := l) later r)

theorem local_layer (s : Slot q) (l : Fin h) (ps : List P.PK)
    (range : i.val ≤ start ∧ start ≤ i.val+1)
    (outside : ¬(s = i ∧ l.val < M.keep i)) :
    project M hh s (tab) x.1.1.2.1.1 l ps (rest M fill i.val (tab) x.1.1.2.1.1 s l) =
      project M hh s (tab) (v) l ps (rest M fill start (tab) (v) s l) := by
  rw [rest,rest,project_emit,project_emit,full_parent M K i x]
  congr 1
  exact List.map_congr_left fun p _ ↦ congrArg (Prod.mk p)
    (local_payload M hh K fill i x start s l p range outside)

theorem render_eq (range : i.val ≤ start ∧ start ≤ i.val+1)
    (now : cut = if i.val < start then min h (M.keep i) else 0) :
    render M hh fill i x.2 x.1.1.2.1.1 (given M fill i x cut) =
      stage M hh fill (world M K i x) start := by
  simp only [render,rebuild_eq M K i x,stage,machine]
  congr 1
  funext u op t
  generalize Repeated.slot q op = s
  unfold packet
  congr 3
  funext l
  dsimp only
  split
  · rename_i yes
    obtain ⟨rfl,on⟩ := yes
    rw [rest,← now]
    exact pivot_layer M hh K fill _ x cut l on _
  rename_i outside
  exact local_layer M hh K fill i x start s l _ range outside

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
