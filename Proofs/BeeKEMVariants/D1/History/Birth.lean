module

public import Proofs.BeeKEMVariants.D1.Controller.Causal
public import Proofs.BeeKEMVariants.D1.Retry.Depth
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace BeeKEMVariants.Dynamic.Birth

open Heap Replay Controller

abbrev Addr (Q M : ℕ) := Fin (Q * (M + 1))

variable {Q M n i j v : ℕ} {q q' : Fin Q}

def slot (q : Fin Q) (i : Fin (M+1)) : Addr Q M := finProdFinEquiv (q,i)

def member (M : ℕ) (q : Fin Q) : Addr Q M := slot q 0

def parent (M : ℕ) (q : Fin Q) (i : ℕ) : Addr Q M :=
  slot q ⟨M-i,by omega⟩

def session (M : ℕ) (q : Fin Q) : Addr Q M := slot q (Fin.last M)

def role (a : Addr Q M) : Role :=
  if a.val % (M+1) = 0 then .member
  else if a.val % (M+1) = M then .session else .parent

theorem slot_val (q : Fin Q) (i : Fin (M+1)) :
    (slot q i).val = q.val * (M+1) + i.val := by
  change i.val + (M+1)*q.val = _
  rw [Nat.mul_comm, Nat.add_comm]

theorem slot_inj {a b : Fin (M+1)} :
    slot q a = slot q' b ↔ q = q' ∧ a = b := by
  rw [slot, slot, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

theorem parent_inj (hi : i ≤ M) (hj : j ≤ M) :
    parent M q i = parent M q' j ↔ q = q' ∧ i = j := by
  refine ⟨fun h ↦ ?_,fun ⟨rfl,rfl⟩ ↦ rfl⟩
  obtain ⟨hq,off⟩ := slot_inj.mp h
  have diff : M-i = M-j := congrArg Fin.val off
  exact ⟨hq,by omega⟩

theorem next (M : ℕ) (h : q < q') : session M q < member M q' := by
  simp only [session, member, Fin.lt_def, slot_val, Fin.val_last, Fin.val_zero]
  have le := Nat.mul_le_mul_right (M+1) (Fin.lt_def.mp h : q.val+1 ≤ q'.val)
  rw [Nat.succ_mul] at le
  omega

private theorem role_slot (q : Fin Q) (a : Fin (M+1)) :
    role (slot q a) =
      if a.val = 0 then .member else if a.val = M then .session else .parent := by
  rw [role,slot_val,Nat.mul_add_mod_of_lt a.isLt]

@[simp] theorem member_role (M : ℕ) (q : Fin Q) : role (member M q) = .member := by
  simp [member,role_slot]

theorem session_role (q : Fin Q) (hm : 0 < M) : role (session M q) = .session := by
  simp [session,role_slot,hm.ne']

theorem parent_role (q : Fin Q) (nm : n ≤ M) (hi : i ∈ parents n) :
    role (parent M q i) = .parent := by
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
  simp [parent,role_slot,show M-i ≠ 0 by omega,show M-i ≠ M by omega]

theorem member_le (M : ℕ) (q : Fin Q) (i : ℕ) : member M q ≤ parent M q i := by
  simp [member,parent,Fin.le_def,slot_val]

theorem child_lt (q : Fin Q) (hi : i < M) (ij : i < j) : parent M q j < parent M q i := by
  simp only [parent,Fin.lt_def,slot_val]
  omega

theorem before_session (M : ℕ) (q : Fin Q) (hi : 0 < i) (hm : 0 < M) :
    parent M q i < session M q := by
  simp only [parent,session,Fin.lt_def,slot_val,Fin.val_last]
  omega

variable {α : Type} {T : Tree (Q*(M+1)) α} {d e : Env (Q*(M+1)) α}
  {t base : Layout (Addr Q M)} {a b : Addr Q M} {D : Finset ℕ}

def ref : Node (Addr Q M) → Addr Q M
  | .leaf x | .fork x _ _ => x

def kind : Node (Addr Q M) → Role
  | .leaf _ => .member
  | .fork .. => .parent

def side (i : ℕ) (r : Bool) := if r then 2*i+1 else 2*i

def Recorded (T : Tree (Q*(M+1)) α) (d : Env (Q*(M+1)) α) (b : Addr Q M) :
    Node (Addr Q M) → Prop
  | .leaf _ => False
  | .fork a l r => role a = .parent ∧ a < b ∧
      T.edge false a d = ptr l ∧ T.edge true a d = ptr r

structure Archive (T : Tree (Q*(M+1)) α) (d : Env (Q*(M+1)) α) (b : Addr Q M)
    (n : ℕ) (t : Layout (Addr Q M)) : Prop where
  wired : Wired n t
  leaf : ∀ j ∈ leaves n, ∃ x, t j = .leaf x ∧ role x = .member ∧ x < b
  saved : ∀ i ∈ parents n, Recorded T d b (t i)

theorem empty : Archive T d b 0 t := by
  refine ⟨?_,?_,?_⟩ <;> intro i hi <;> simp [leaves,parents] at hi

theorem Archive.timed (p : Archive T d b n t) (pos : 0 < i) (lt : i < 2*n) :
    ref (t i) < b ∧ role (ref (t i)) = kind (t i) := by
  by_cases inside : i < n
  · have hi : i ∈ parents n := Finset.mem_Ico.mpr ⟨pos,inside⟩
    obtain ⟨x,hx⟩ := p.wired i hi
    have h := p.saved i hi
    rw [hx,Recorded] at h
    rw [hx]
    exact ⟨h.2.1,h.1⟩
  obtain ⟨x,hx,k,h⟩ := p.leaf i (leaf_iff.mpr ⟨le_of_not_gt inside,lt⟩)
  rw [hx]
  exact ⟨h,k⟩

theorem Archive.points (p : Archive T d b n t) : Points T t n d := by
  constructor
  · intro j hj
    obtain ⟨x,hx,_⟩ := p.leaf j hj
    exact ⟨x,hx⟩
  intro i hi
  obtain ⟨x,hx⟩ := p.wired i hi
  have h := p.saved i hi
  rw [hx,Recorded] at h
  exact ⟨x,hx,h.2.2⟩

theorem Archive.keep (p : Archive T d a n t) (le : a ≤ b)
    (same : ∀ x < a, ∀ r, T.edge r x e = T.edge r x d) : Archive T e b n t := by
  refine ⟨p.wired,?_,?_⟩
  · intro j hj
    obtain ⟨x,hx,k,h⟩ := p.leaf j hj
    exact ⟨x,hx,k,h.trans_le le⟩
  intro i hi
  obtain ⟨x,hx⟩ := p.wired i hi
  have h := p.saved i hi
  rw [hx,Recorded] at h ⊢
  rw [same x h.2.1 false, same x h.2.1 true]
  exact ⟨h.1,h.2.1.trans_le le,h.2.2⟩

structure Plan (T : Tree (Q*(M+1)) α) (d : Env (Q*(M+1)) α) (q : Fin Q)
    (n : ℕ) (D : Finset ℕ) (t : Layout (Addr Q M)) : Prop where
  size : n ≤ M
  wired : Wired n t
  leaf : ∀ j ∈ leaves n, ∃ x, t j = .leaf x ∧ role x = .member ∧ x ≤ member M q
  fresh : ∀ i ∈ parents n, i ∈ D → ref (t i) = parent M q i
  kept : ∀ i ∈ parents n, i ∉ D → Recorded T d (member M q) (t i)

theorem build_earlier (nm : n ≤ M) (hi : i ∈ parents n) (new : i ∈ D) (r : Bool)
    (prior : ∀ j, 0 < j → j < 2*n → (n ≤ j ∨ j ∉ D) → ref (base j) ≤ member M q) :
    let u := build n base D (parent M q)
    ref (u (side i r)) < ref (u i) ∧ role (ref (u i)) = .parent := by
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have rel : i < side i r ∧ side i r < 2*n := by cases r <;> simp [side] <;> omega
  have eq : ref (build n base D (parent M q) i) = parent M q i := by
    rw [build,dite_eq_left ⟨pos,lt,new⟩]
    rfl
  dsimp only
  rw [eq]
  refine ⟨?_,parent_role q nm hi⟩
  have step := child_lt q (lt.trans_le nm) rel.1
  rw [build]
  split
  · exact step
  rename_i bad
  have hj : 0 < side i r := by omega
  have stay : n ≤ side i r ∨ side i r ∉ D := by
    by_cases live : side i r ∈ D
    · exact .inl (le_of_not_gt fun h ↦ bad ⟨hj,h,live⟩)
    exact .inr live
  exact (prior _ hj rel.2 stay).trans_lt ((member_le _ _ _).trans_lt step)

private theorem built (nm : n ≤ M)
    (wired : Wired n (build n base D (parent M q)))
    (leaf : ∀ j ∈ leaves n, ∃ x, base j = .leaf x ∧ role x = .member ∧ x ≤ member M q)
    (kept : ∀ i ∈ parents n, i ∉ D → Recorded T d (member M q) (base i)) :
    Plan T d q n D (build n base D (parent M q)) := by
  refine ⟨nm,wired,?_,?_,?_⟩
  · intro j hj
    rw [build_leaf _ (leaf_iff.mp hj).1]
    exact leaf j hj
  · intro i hi changed
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
    rw [build,dite_eq_left ⟨pos,lt,changed⟩]
    rfl
  intro i hi stay
  rw [build_old _ stay]
  exact kept i hi stay

private theorem Archive.old_leaf (p : Archive T d a n t) (hj : j ∈ leaves n) :
    ∃ x, t j = .leaf x ∧ role x = .member ∧ x ≤ a := by
  obtain ⟨x,hx,k,h⟩ := p.leaf j hj
  exact ⟨x,hx,k,h.le⟩

theorem Archive.rotate (p : Archive T d (member M q) n t) (nm : n ≤ M) (hv : v ∈ leaves n) :
    Plan T d q n (path v) (Heap.rotate t n v (member M q) (parent M q)) := by
  apply built nm (Wired.rotate _ _ p.wired hv)
  · intro j hj
    by_cases eq : j = v
    · exact ⟨_, by rw [eq,Function.update_self], member_role M q, le_rfl⟩
    rw [Function.update_of_ne eq]
    exact p.old_leaf hj
  intro i hi _
  rw [Function.update_of_ne ((Finset.mem_Ico.mp hi).2.trans_le (leaf_iff.mp hv).1).ne]
  exact p.saved i hi

theorem Archive.grow (p : Archive T d (member M q) n t) (nm : n+1 ≤ M) :
    Plan T d q (n+1) (addPath n) (Heap.grow t n (member M q) (parent M q)) := by
  apply built nm (Wired.grow _ _ p.wired)
  · intro j hj
    rw [leaf_iff] at hj
    simp only [growBase,Function.update_apply]
    split
    · exact ⟨_,rfl,member_role M q,le_rfl⟩
    split
    · exact p.old_leaf (leaf_iff.mpr (by omega))
    exact p.old_leaf (leaf_iff.mpr (by omega))
  intro i hi keep
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have ne : i ≠ n := by
    rintro rfl
    exact keep (add_one pos).1
  simp only [growBase, Function.update_of_ne (show i ≠ 2*n+1 by omega),
    Function.update_of_ne (show i ≠ 2*n by omega)]
  exact p.saved i (Finset.mem_Ico.mpr ⟨pos,by omega⟩)

theorem Archive.shrink (p : Archive T d (member M q) n t) (nm : n-1 ≤ M)
    (hv : v ∈ leaves n) :
    Plan T d q (n-1) (removePath n v) (Heap.shrink t n v (parent M q)) := by
  apply built nm (Wired.shrink _ p.wired hv)
  · intro j hj
    have eq := shrink_leaf (parent M q) (t := t) (v := v) hj
    rw [Heap.shrink,build_leaf _ (leaf_iff.mp hj).1] at eq
    rw [eq]
    exact p.old_leaf (beforeShrink_ok hv hj).1
  intro i hi _
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have ne : i ≠ v := by rw [leaf_iff] at hv; omega
  simp only [shrinkBase, Function.update_of_ne lt.ne, Function.update_of_ne ne]
  exact p.saved i (Finset.mem_Ico.mpr ⟨pos,by omega⟩)

theorem rebuild (nm : n ≤ M)
    (leaf : ∀ j ∈ leaves n, ∃ x, base j = .leaf x ∧ role x = .member ∧ x ≤ member M q) :
    Plan T d q n (parents n) (build n base (parents n) (parent M q)) :=
  built nm (full_rebuild _ _ _) leaf (fun _ hi no ↦ (no hi).elim)

theorem Plan.timed (p : Plan T d q n D t) (pos : 0 < i) (lt : i < 2*n) :
    role (ref (t i)) = kind (t i) ∧ ref (t i) ≤ parent M q i := by
  by_cases inside : i < n
  · have hi : i ∈ parents n := Finset.mem_Ico.mpr ⟨pos,inside⟩
    obtain ⟨x,hx⟩ := p.wired i hi
    by_cases changed : i ∈ D
    · rw [p.fresh i hi changed,parent_role q p.size hi,hx]
      exact ⟨rfl,le_rfl⟩
    have h := p.kept i hi changed
    rw [hx,Recorded] at h
    rw [hx]
    exact ⟨h.1,h.2.1.le.trans (member_le M q i)⟩
  obtain ⟨x,hx,k,h⟩ := p.leaf i (leaf_iff.mpr ⟨le_of_not_gt inside,lt⟩)
  rw [hx]
  exact ⟨k,h.trans (member_le M q i)⟩

theorem Plan.earlier (p : Plan T d q n D t) (hi : i ∈ parents n) (r : Bool) :
    ref (t (side i r)) < parent M q i ∧
      role (ref (t (side i r))) = kind (t (side i r)) := by
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have rel : i < side i r ∧ side i r < 2*n := by cases r <;> simp [side] <;> omega
  have child := p.timed (by omega : 0 < side i r) rel.2
  exact ⟨child.2.trans_lt (child_lt _ (lt.trans_le p.size) rel.1),child.1⟩

theorem Plan.fork (p : Plan T d q n D t) (hi : i ∈ parents n) (new : i ∈ D) :
    role (ref (t i)) = .parent ∧ ref (t i) < session M q ∧
      (∀ r, ref (t (side i r)) < ref (t i)) ∧
      ∀ j ∈ leaves n, role (ref (t j)) = .member ∧ ref (t j) < ref (t i) := by
  rw [p.fresh i hi new]
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  have nm := p.size
  refine ⟨parent_role q nm hi,before_session M q pos (by omega),
    fun r ↦ (p.earlier hi r).1,?_⟩
  intro j hj
  obtain ⟨x,hx,hk,h⟩ := p.leaf j hj
  rw [hx,ref]
  refine ⟨hk,h.trans_lt ?_⟩
  simp only [member,parent,Fin.lt_def,slot_val,Fin.val_zero]
  omega

theorem pointer_eq {w : Node (Addr Q M)} {r : Bool}
    (k : role b = .parent ∨ role b = .session ∧ r = false)
    (prior : ref w < b) (type : role (ref w) = kind w) :
    pointer role b r (some (ref w)) = ptr w := by
  have ok : ¬ (role b = .member ∨ role b = .session ∧ r = true) := by
    rcases k with h | ⟨h,rfl⟩ <;> simp [h]
  unfold pointer
  rw [ite_eq_right ok]
  cases w <;> simp_all [ref,kind,ptr]

theorem Plan.new_edge (p : Plan T d q n D t) (hi : i ∈ parents n) (r : Bool) :
    pointer role (parent M q i) r (some (ref (t (side i r)))) = ptr (t (side i r)) :=
  pointer_eq (.inl (parent_role q p.size hi)) (p.earlier hi r).1 (p.earlier hi r).2

section Controller

variable {P S W A : Type} {π : Primitive P S W}
  {L : Program (Q*(M+1)) P S W A} {x y : Lane (Q*(M+1)) P S W}

def requestAt (π : Primitive P S W) (L : Program (Q*(M+1)) P S W A)
    (x : Lane (Q*(M+1)) P S W) (a : Addr Q M) (r : Bool) : Option (Addr Q M) :=
  L.request a (prefixAt π L x a.val).value r

theorem Archive.persist (p : Archive (tree π L) x a n t) (le : a ≤ b)
    (same : ∀ z < a, x z = y z) : Archive (tree π L) y b n t := by
  apply p.keep le
  intro z hz r
  have eq : prefixAt π L y z.val = prefixAt π L x z.val :=
    Controller.prior π L fun c h ↦ (same c ((Fin.lt_def.mpr h).trans hz)).symm
  exact congrArg (fun u ↦ L.edge z u r) (congrArg Result.value eq)

theorem Plan.commit (p : Plan (tree π L) x q n D t) (roles : L.role = role)
    (read : ∀ i ∈ parents n, i ∈ D → ∀ r,
      requestAt π L x (parent M q i) r = some (ref (t (side i r)))) :
    Archive (tree π L) x (session M q) n t := by
  refine ⟨p.wired,?_,?_⟩
  · intro j hj
    obtain ⟨a,eq,k,le⟩ := p.leaf j hj
    have bound := p.size
    rw [leaf_iff] at hj
    exact ⟨a,eq,k,le.trans_lt ((member_le M q 1).trans_lt
      (before_session M q (by decide) (by omega)))⟩
  intro i hi
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp hi
  obtain ⟨a,eq⟩ := p.wired i hi
  have prior := before_session M q pos (by have nm := p.size; omega)
  by_cases h : i ∈ D
  · have birth := p.fresh i hi h
    rw [eq,ref] at birth
    subst a
    rw [eq,Recorded]
    have out (r : Bool) :
        (tree π L).edge r (parent M q i) x = ptr (t (side i r)) := by
      change pointer L.role (parent M q i) r (requestAt π L x (parent M q i) r) = _
      rw [roles,read i hi h]
      exact p.new_edge hi r
    exact ⟨parent_role q p.size hi,prior,out false,out true⟩
  have old := p.kept i hi h
  rw [eq,Recorded] at old ⊢
  exact ⟨old.1,old.2.1.trans ((member_le M q i).trans_lt prior),old.2.2⟩

theorem Archive.session_of_request (p : Archive (tree π L) x (session M q) n t)
    (hn : 0 < n) (nm : n ≤ M) (roles : L.role = role)
    (root : requestAt π L x (session M q) false = some (ref (t 1))) :
    Session (tree π L) M x (session M q) := by
  have k := session_role q (hn.trans_le nm)
  have h := p.timed (i := 1) (by decide) (by omega)
  refine ⟨n,t,hn,nm,p.points,?_,?_⟩
  · change pointer L.role _ false (requestAt π L x (session M q) false) = _
    rw [roles,root]
    exact pointer_eq (.inr ⟨k,rfl⟩) h.1 h.2
  change pointer L.role (session M q) true _ = _
  rw [roles]
  simp [pointer,k]

end Controller

section Projection

variable {β : Type} (f : α → β)

def rename : Node α → Node β
  | .leaf u => .leaf (f u)
  | .fork a l r => .fork (f a) (rename l) (rename r)

theorem rename_dep (w : Node α) (z : β) :
    (rename f w).dep z ↔ ∃ a, w.dep a ∧ f a = z := by
  induction w with
  | leaf x => simp [rename,Node.dep,eq_comm]
  | fork _ _ _ hl hr => simp only [rename,Node.dep,hl,hr,or_and_right,exists_or]

private theorem rename_build_at (t : Layout α) (nm : ℕ → α) (D : Finset ℕ) (n i : ℕ) :
    rename f (build n t D nm i) = build n (rename f ∘ t) D (f ∘ nm) i := by
  conv_lhs => rw [build]
  conv_rhs => rw [build]
  split
  · rw [rename,rename_build_at t nm D n (2*i),rename_build_at t nm D n (2*i+1)]
    rfl
  rfl
termination_by n-i
decreasing_by all_goals omega

variable (u : Layout α) (nm : ℕ → α) (m v : ℕ) (leaf : α)

theorem rename_build :
    rename f ∘ build m u D nm = build m (rename f ∘ u) D (f ∘ nm) :=
  funext (rename_build_at f u nm D m)

theorem rename_rotate :
    rename f ∘ Heap.rotate u m v leaf nm =
      Heap.rotate (rename f ∘ u) m v (f leaf) (f ∘ nm) := by
  rw [Heap.rotate,rename_build,Function.comp_update,rename,Heap.rotate]

theorem rename_grow :
    rename f ∘ Heap.grow u m leaf nm =
      Heap.grow (rename f ∘ u) m (f leaf) (f ∘ nm) := by
  rw [Heap.grow,rename_build,Heap.grow,growBase,Function.comp_update,Function.comp_update,rename]
  rfl

theorem rename_shrink :
    rename f ∘ Heap.shrink u m v nm =
      Heap.shrink (rename f ∘ u) m v (f ∘ nm) := by
  rw [Heap.shrink,rename_build,Heap.shrink]
  simp only [shrinkBase,Function.comp_update,Function.comp_apply]
  rw [Function.apply_update (fun _ : ℕ ↦ rename f) u v (u (2*m-1)) (2*m-2)]
  rfl

end Projection

section Issued

def issued (f : Fin Q → Bool) (k : ℕ) := ((List.finRange Q).take k).filter f

def lookup (f : Fin Q → Bool) : ℕ → Option (Fin Q)
  | 0 => none
  | i+1 => ((List.finRange Q).filter f)[i]?

variable {f g : Fin Q → Bool} {k : ℕ}

theorem issued_step (f : Fin Q → Bool) (q : Fin Q) :
    issued f (q.val+1) = if f q then issued f q.val ++ [q] else issued f q.val := by
  have h : q.val < (List.finRange Q).length := by simp
  simp only [issued,List.take_succ_eq_append_getElem h,List.filter_append,
    List.getElem_finRange]
  cases hh : f q <;> simp [hh]

theorem lookup_prefix (h : i < (issued f k).length) :
    lookup f (i+1) = (issued f k)[i]? := by
  have pre : (issued f k).IsPrefix ((List.finRange Q).filter f) :=
    List.IsPrefix.filter f (List.take_prefix ..)
  rw [lookup,List.getElem?_eq_getElem (h.trans_le pre.length_le),
    List.getElem?_eq_getElem h,pre.getElem h]

theorem lookup_new (h : f q = true) :
    lookup f ((issued f q.val).length+1) = some q := by
  rw [lookup_prefix (k := q.val+1) (by simp [issued_step,h]),issued_step,ite_eq_left h]
  simp

theorem lookup_mono (a : lookup f i = some q) (b : lookup f j = some q') (lt : i < j) :
    q < q' := by
  cases i with
  | zero => contradiction
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have ord : (List.finRange Q).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj h
        simp [Fin.lt_def,h]
      rw [lookup] at a b
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp a
      obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp b
      exact (ord.filter f).rel_getElem_of_lt hi hj (by omega)

theorem lookup_real (h : lookup f i = some q) : f q = true := by
  cases i with
  | zero => contradiction
  | succ i => exact (List.mem_filter.mp (List.mem_of_getElem? h)).2

theorem lookup_old (pos : 0 < i) (before : i ≤ (issued f k).length) :
    ∃ q : Fin Q, q.val < k ∧ lookup f i = some q := by
  cases i with
  | zero => omega
  | succ i =>
    have hit := (lookup_prefix (f := f) (i := i) (k := k) before).trans
      (List.getElem?_eq_getElem before)
    refine ⟨_,?_,hit⟩
    have mem := (List.mem_filter.mp (List.getElem_mem (l := issued f k) before)).1
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_take,List.getElem_finRange] at eq
    rw [← eq]
    simp only [List.length_take] at hj
    exact (lt_min_iff.mp hj).1

theorem lookup_unique (a : lookup f i = some q) (b : lookup f j = some q) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim ((lt_irrefl q) (lookup_mono a b lt))
  · exact eq
  exact False.elim ((lt_irrefl q) (lookup_mono b a gt))

theorem lookup_iff :
    lookup f i = some q ↔ f q = true ∧ i = (issued f q.val).length+1 := by
  refine ⟨fun h ↦ ⟨lookup_real h,lookup_unique h (lookup_new (lookup_real h))⟩,?_⟩
  rintro ⟨h,rfl⟩
  exact lookup_new h

theorem lookup_agree (a : lookup f i = some q) (same : ∀ z ≤ q, f z = g z) :
    lookup g i = some q := by
  have eq : issued f q.val = issued g q.val := by
    refine List.filter_congr ?_
    intro z h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take,List.getElem_finRange]
    apply same
    simp only [List.length_take] at hj
    exact (lt_min_iff.mp hj).1.le
  rw [lookup_iff,same q le_rfl,eq] at a
  exact lookup_iff.mpr a

abbrev Symbol (Q M : ℕ) := ℕ ⊕ Addr Q M

def tag (Q M : ℕ) : ℕ ↪ Symbol Q M := ⟨Sum.inl,fun _ _ h ↦ Sum.inl.inj h⟩

def names (M : ℕ) (q : Fin Q) (i : ℕ) : Symbol Q M := .inr (parent M q i)

def project (M : ℕ) (f : Fin Q → Bool) (fallback : Fin Q) : Symbol Q M → Addr Q M
  | .inl i => member M ((lookup f i).getD fallback)
  | .inr a => a

@[simp] theorem project_names (M : ℕ) (f : Fin Q → Bool) (z q : Fin Q) :
    project M f z ∘ names M q = parent M q := rfl

theorem project_tag (M : ℕ) (z : Fin Q) (h : lookup f i = some q) :
    project M f z (tag Q M i) = member M q := by
  change member M ((lookup f i).getD z) = _
  rw [h]
  rfl

theorem project_new (M : ℕ) (z : Fin Q) (h : f q = true) :
    project M f z (tag Q M ((issued f q.val).length+1)) = member M q :=
  project_tag M z (lookup_new h)

theorem project_old (M : ℕ) (z : Fin Q) (pos : 0 < i) (le : i ≤ (issued f q.val).length) :
    project M f z (tag Q M i) < member M q ∧ role (project M f z (tag Q M i)) = .member := by
  obtain ⟨r,lt,h⟩ := lookup_old pos le
  rw [project_tag M z h]
  have bound : member M r ≤ session M r := by simp [member,session,Fin.le_def,slot_val]
  exact ⟨bound.trans_lt (next M lt),member_role _ _⟩

theorem project_agree (M : ℕ) (z w : Fin Q) (pos : 0 < i)
    (le : i ≤ (issued f k).length) (same : ∀ z : Fin Q, z.val < k → f z = g z) :
    project M f z (tag Q M i) = project M g w (tag Q M i) := by
  obtain ⟨r,lt,h⟩ := lookup_old pos le
  rw [project_tag M z h,project_tag M w (lookup_agree h
    (fun c hc ↦ same c ((Fin.le_def.mp hc).trans_lt lt)))]

theorem project_dep {u : Node (Symbol Q M)} (z : Fin Q)
    (support : ∀ a, u.dep a → ∃ j r, a = tag Q M j ∧ lookup f j = some r)
    (hit : lookup f i = some q) :
    (rename (project M f z) u).dep (member M q) ↔ u.dep (tag Q M i) := by
  rw [rename_dep]
  refine ⟨?_,fun h ↦ ⟨_,h,project_tag M z hit⟩⟩
  rintro ⟨a,dep,eq⟩
  obtain ⟨j,r,rfl,ok⟩ := support a dep
  rw [project_tag M z ok,member,member,slot_inj] at eq
  obtain rfl := eq.1
  rwa [lookup_unique hit ok]

theorem project_rebuild {u : Layout (Symbol Q M)} (z : Fin Q) (nm : n ≤ M)
    (leaf : ∀ j ∈ leaves n, ∃ i r, u j = .leaf (tag Q M i) ∧ lookup f i = some r ∧ r ≤ q) :
    Plan T d q n (parents n) (rename (project M f z) ∘ build n u (parents n) (names M q)) := by
  rw [rename_build,project_names]
  apply rebuild nm
  intro j hj
  obtain ⟨i,r,e,h,le⟩ := leaf j hj
  rw [Function.comp_apply,e,rename,project_tag M z h]
  refine ⟨_,rfl,member_role _ _,?_⟩
  simp only [member,Fin.le_def,slot_val,Fin.val_zero,Nat.add_zero]
  exact Nat.mul_le_mul_right _ le

end Issued

end BeeKEMVariants.Dynamic.Birth
