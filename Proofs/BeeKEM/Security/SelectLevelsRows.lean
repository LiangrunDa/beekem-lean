module

public import Proofs.BeeKEM.Security.SelectLevelsMachine
public import Proofs.BeeKEM.Security.SelectLevelsGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

theorem Profile.Sources.passed {M : Profile m q} {hh : 0 < h} {x : Draw P m q h}
    {v : BeeKEM.Sample (User m) P} (src : M.Sources x v) (ok : Origin.Allocated hh x v) :
    Gate.Passed (check M (table x)) v := by
  rw [Gate.passed_iff]
  intro op mem a τ sent t j lt p hp
  apply (check_iff M (table x) op j p).mpr
  by_cases selected : j+1 < M.keep (Repeated.slot q op)
  · obtain ⟨dst, older, marked, value⟩ := src op mem a τ sent j lt selected p hp
    exact ⟨dst, older, by simp [Profile.allow, marked], value⟩
  · have focus := Ancestor.focus v.honest mem sent lt
    obtain ⟨dst, older, _, value⟩ := (ok.inputs mem sent lt focus).2 p hp
    exact ⟨dst, older, by simp [Profile.allow, not_lt.mp selected], value⟩

theorem passed_iff {M : Profile m q} {hh : 0 < h} {x : Draw P m q h}
    {v : BeeKEM.Sample (User m) P} (ok : Origin.Allocated hh x v) :
    Gate.Passed (check M (table x)) v ↔ M.Sources x v := by
  refine ⟨fun passes op mem a τ sent j lt active p hp ↦ ?_,fun src ↦ src.passed ok⟩
  obtain ⟨dst,old,marked,value⟩ := (check_iff M (table x) op j p).mp
    ((Gate.passed_iff _ _).mp passes op mem a τ sent j lt p hp)
  exact ⟨dst,old,by simpa [Profile.allow,not_le.mpr active] using marked,value⟩

variable (M : Profile m q) (K : Keys P) (i : Slot q) (x : Sample P n m q h)

theorem name_keep {a : Address m q h} (off : M.mark a = false) :
    (world M K i x).1 a = x.1.1.2.1.1.1 a := by
  simp only [world,refresh,assign,fromSlot,off,Bool.false_eq_true,↓reduceIte,Sum.elim_inl]

theorem name_now (l : Fin h) (active : l.val < M.keep i) :
    (world M K i x).1 (focus i l) = (x.1.2 l).1 := by
  dsimp only [world,refresh,assign,fromSlot]
  rw [ite_eq_left (show M.mark (focus i l) = true from
    decide_eq_true active)]
  exact merge_focus i (x.1.1.2.1.1.1,(parts K x).2.1) l

theorem name_old {a : Address m q h} (was : old i a) (marked : M.mark a = true) :
    table (world M K i x) a = x.2 (code m q h a) := by
  dsimp only [table,world,refresh,assign,fromSlot]
  rw [ite_eq_left marked]
  change (merge i (x.1.1.2.1.1.1,(parts K x).2.1) a).1 = _
  rw [merge_old _ _ was]
  rfl

theorem name_later {s : Slot q} (lt : i < s) (l : Fin h) :
    (world M K i x).1 (focus s l) = x.1.1.2.1.1.1 (focus s l) := by
  dsimp only [world,refresh,assign,fromSlot]
  split
  · exact merge_later lt (x.1.1.2.1.1.1,(parts K x).2.1) l
  rfl

theorem name_off {s : Slot q} {l : Fin h} (inactive : M.keep s ≤ l.val) :
    (world M K i x).1 (focus s l) = x.1.1.2.1.1.1 (focus s l) :=
  name_keep M K i x (decide_eq_false (not_lt.mpr inactive))

theorem row_else {s : Slot q} (ne : s ≠ i) :
    (world M K i x).2 s = x.1.1.2.1.1.2 s :=
  Function.update_of_ne ne _ _

theorem row_now :
    (world M K i x).2 i = mixRow M i (x.1.1.2.1.1.2 i)
      (x.1.1.1.1,fun l ↦ (x.1.2 l).2) := Function.update_self ..

theorem root_eq (s : Slot q) :
    root (world M K i x) s = root x.1.1.2.1.1 s := by
  by_cases eq : s = i
  · subst s; rw [root,row_now]; rfl
  · rw [root,row_else M K i x eq]; rfl

theorem book_same :
    book M.leaves (world M K i x) = book M.leaves x.1.1.2.1.1 := by
  unfold book
  apply congrArg (fun f ↦ List.filterMap f (List.ofFn (code m q h).symm))
  funext a
  cases keep : M.leaves.mark a with
  | true => rfl
  | false =>
    exact congrArg some (name_keep M K i x (Bool.eq_false_iff.mpr fun hit ↦
      Bool.false_ne_true (keep.symm.trans (leaves_cover M hit))))

theorem tags_eq :
    Function.update (Derived.tags x.1.1.2.1.1) i x.1.1.1.1.1 = Derived.tags (world M K i x) := by
  funext s
  by_cases eq : s = i
  · subst s
    rw [Function.update_self,Derived.tags,row_now]
    rfl
  · rw [Function.update_of_ne eq,Derived.tags,Derived.tags,row_else M K i x eq]

theorem shared_eq {s : Slot q} {l : Fin h} {r : Index m q h}
    (on : shared M s l r = true) (eq : s = i) :
    (((world M K i x).2 s).2 l).2 r = (x.1.2 l).2.2 r := by
  subst s
  simp [row_now,mixRow,on]

theorem private_eq {s : Slot q} {l : Fin h} {r : Index m q h}
    (off : shared M s l r = false) :
    (((world M K i x).2 s).2 l).2 r = ((x.1.1.2.1.1.2 s).2 l).2 r := by
  by_cases eq : s = i
  · subst s; simp [row_now,mixRow,off]
  rw [row_else M K i x eq]

theorem rebuild_eq (fill : P.SK) (cut : Nat) :
    rebuild M i x.1.1.2.1.1 x.2 (given M fill i x cut) = table (world M K i x) := by
  have f (l : Fin h) (active : l.val < M.keep i) :
      (given M fill i x cut l).focus = (x.1.2 l).1.1 := by
    unfold given emit frames
    dsimp only
    split <;> simp only [frame,Batch.Public.pack,Batch.view,Batch.Pool.place,
      ite_eq_left active]
  funext a
  by_cases mark : M.mark a = true
  · rw [rebuild,fromSlot,ite_eq_left mark]
    dsimp only [table,world,refresh,assign,fromSlot]
    rw [ite_eq_left mark]
    rcases a with u | ⟨j,l⟩ | ⟨j,l⟩
    · rfl
    · rfl
    · unfold use
      split
      · rfl
      split
      · rename_i eq
        subst j
        exact f l (of_decide_eq_true mark)
      rfl
  rw [rebuild,fromSlot,ite_eq_right mark,table,name_keep M K i x (Bool.eq_false_iff.mpr mark)]
  rfl

variable (g : MapKey P n) (M : Profile m q) (K : Keys P) (i : Slot q)
    (x : Sample P n m q h)

theorem blend_eq (a : Plain.Grid n q h)
    (d : Fin h → Bits n) (s c : Nat) (range : i.val ≤ s ∧ s ≤ i.val+1)
    (now : c = if i.val < s then min h (M.keep i) else 0) :
    blend g M x.1.1.2.1.1 a i x.1.1.1.1.1 (pick g x d c) =
      matrix g M (world M K i x) (Function.update a i d) s := by
  funext u l
  by_cases eq : u = i
  · subst u
    rw [blend,Function.update_self,matrix,Function.update_self]
    by_cases active : l.val < M.keep i
    · have both := lt_min l.isLt active
      by_cases lt : i.val < s
      · simp [pick,now,lt,both,active]
      simp [pick,now,lt,active,raw,Derived.tags,row_now,mixRow,name_now M K i x l active]
    simp [active,raw,Derived.tags,row_now,mixRow,name_off M K i x (not_lt.mp active)]
  have ne := mt Fin.ext eq
  have same : u.val < s ↔ u.val < i.val := by omega
  rw [blend,Function.update_of_ne eq,matrix,matrix,Function.update_of_ne eq]
  simp only [same]
  split
  · rfl
  rename_i quiet
  rw [raw,raw,Derived.tags,Derived.tags,row_else M K i x eq]
  by_cases later : i < u
  · rw [name_later M K i x later]
  rw [name_off M K i x (not_lt.mp fun lt ↦ quiet
    ⟨show u < i from lt_of_le_of_ne (not_lt.mp later) eq,lt⟩)]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
