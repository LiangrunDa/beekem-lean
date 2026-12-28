module

public import Proofs.BeeKEM.Security.CommonPackRotationEvents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

variable {U : Type} {a x : U} {rs : List (Row U)} {r z : Row U}
    {jobs : List (Turn U)} {e j i p : Nat} {c : Turn U}

structure Span (rs : List (Row U)) (e p : Nat) (c : Turn U) : Prop where
  start : ∃ r, Here rs e p r ∧ r.asked = true
  stop : Here rs e (p+c.2+1) ⟨c.1,.restore⟩
  inside : ∀ j, p < j → j ≤ p+c.2 → Here rs e j ⟨c.1,.ordinary⟩

theorem Span.prepend (h : Span rs (e+j) p c) (pre : List (Row U)) (len : pre.length = j) :
    Span (pre ++ rs) e p c := by
  obtain ⟨s,hit,ask⟩ := h.start
  exact ⟨⟨s,hit.prepend pre len,ask⟩,h.stop.prepend pre len,
    fun n lo hi ↦ (h.inside n lo hi).prepend pre len⟩

theorem Span.separate (h : Span rs e p c) (hit : Here rs e j r) (ask : r.asked = true)
    (before : j < p+c.2+1) : j ≤ p := by
  by_contra! late
  have eq := hit.unique (h.inside j late (Nat.le_of_lt_succ before))
  rw [eq] at ask
  contradiction

theorem Span.first (c : Turn U) (e : Nat) (ask : r.asked = true) (tail : List (Row U)) :
    Span (r :: (page c ++ tail)) e e c := by
  refine ⟨⟨r,List.mem_cons_self,ask⟩,?_,?_⟩
  · have mem : Here (page c) (e+1) (e+c.2+1) ⟨c.1,.restore⟩ := by
      rw [Here,page,List.zipIdx_append,List.length_replicate,
        show e+1+c.2 = e+c.2+1 by omega]
      exact List.mem_append_right _ List.mem_cons_self
    exact List.mem_cons_of_mem _ (mem.append tail)
  intro j lo hi
  have lt : j-(e+1) < (List.replicate c.2 (Row.mk c.1 .ordinary)).length := by
    rw [List.length_replicate]
    omega
  have mem : Here (List.replicate c.2 (Row.mk c.1 .ordinary)) (e+1) j ⟨c.1,.ordinary⟩ := by
    rw [Here]
    refine List.mem_iff_getElem.mpr ⟨j-(e+1),by simpa only [List.length_zipIdx] using lt,?_⟩
    rw [List.getElem_zipIdx,List.getElem_replicate,Nat.add_sub_of_le lo]
  exact List.mem_cons_of_mem _ ((mem.append [⟨c.1,.restore⟩]).append tail)

theorem block (ask : z.asked = true)
    (hit : Here (z :: jobs.flatMap page) e i r) (lt : e < i) :
    ∃ p c, c ∈ jobs ∧ Span (z :: jobs.flatMap page) e p c ∧ p < i ∧ i ≤ p+c.2+1 := by
  induction jobs generalizing e z with
  | nil =>
    have hi := hit.bounds.2
    simp only [List.flatMap_nil,List.length_cons,List.length_nil] at hi
    omega
  | cons c jobs ih =>
    rw [List.flatMap_cons] at hit ⊢
    by_cases early : i ≤ e+c.2+1
    · exact ⟨e,c,List.mem_cons_self,Span.first c e ask _,lt,early⟩
    let pre := z :: List.replicate c.2 (Row.mk c.1 .ordinary)
    let after := Row.mk c.1 .restore :: jobs.flatMap page
    have len : pre.length = c.2+1 := by simp [pre]
    have eq : z :: (page c ++ jobs.flatMap page) = pre ++ after := by
      simp only [pre,after,page,List.append_assoc,List.cons_append,List.nil_append]
    rw [eq,Here,List.zipIdx_append,len] at hit
    have right := (List.mem_append.mp hit).resolve_left fun old ↦
      early (by have hi := (List.mem_zipIdx old).2.1; rw [len] at hi; omega)
    obtain ⟨p,d,mem,inside,lo,hi⟩ := ih (z := ⟨c.1,.restore⟩) rfl right (by omega)
    exact ⟨p,d,List.mem_cons_of_mem _ mem,eq.symm ▸ inside.prepend pre len,lo,hi⟩

theorem Here.after_start (h : Here (rows a jobs) e i r) (ne : r.kind ≠ .opening) : e < i := by
  have le := h.bounds.1
  rcases le.eq_or_lt with rfl | lt
  · have same := h.unique (z := ⟨a,.opening⟩) List.mem_cons_self
    exact (ne (congrArg Row.kind same)).elim
  exact lt

theorem Here.span (h : Here (rows a jobs) e i ⟨x,.restore⟩) :
    ∃ p d, (x,d) ∈ jobs ∧ Span (rows a jobs) e p (x,d) ∧ i = p+d+1 := by
  obtain ⟨p,⟨u,d⟩,mem,inside,lo,hi⟩ := block rfl h (h.after_start (by simp))
  change i ≤ p+d+1 at hi
  have eq : i = p+d+1 := by
    by_contra bad
    have same := h.unique (inside.inside i lo (by dsimp; omega))
    cases (Row.mk.inj same).2
  subst i
  have same := h.unique inside.stop
  have id : x = u := (Row.mk.inj same).1
  subst u
  exact ⟨p,d,mem,inside,rfl⟩

theorem Here.future (h : Here (rows a jobs) e i r) (off : r.asked = false)
    (other : Here (rows a jobs) e j z) (on : z.asked = true)
    (before : i < j) (ne : r.author ≠ z.author) :
    ∃ t, i < t ∧ t < j ∧ Here (rows a jobs) e t ⟨r.author,.restore⟩ := by
  have ordinary : r.kind = .ordinary :=
    Classical.byContradiction fun diff ↦ Bool.false_ne_true (off.symm.trans (decide_eq_true diff))
  obtain ⟨p,c,_,inside,lo,hi⟩ := block rfl h (h.after_start (by simp [ordinary]))
  have middle : i < p+c.2+1 :=
    lt_of_le_of_ne hi fun same ↦ by
      subst i
      have eq := h.unique inside.stop
      rw [eq] at off
      contradiction
  have author : r.author = c.1 := congrArg Row.author (h.unique (inside.inside i lo (Nat.le_of_lt_succ middle)))
  have ahead : p+c.2+1 ≤ j :=
    le_of_not_gt fun bad ↦ (lo.trans before).not_ge (inside.separate other on bad)
  refine ⟨_,middle,lt_of_le_of_ne ahead ?_,?_⟩
  · intro same
    subst j
    have eq : c.1 = z.author := congrArg Row.author (inside.stop.unique other)
    exact ne (author.trans eq)
  rw [author]
  exact inside.stop

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
