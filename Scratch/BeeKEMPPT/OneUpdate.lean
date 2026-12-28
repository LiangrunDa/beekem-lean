import Proofs.BeeKEM.Security.LayerShape
import Proofs.BeeKEM.Security.Catalogue
import Proofs.BeeKEM.Security.GeneralTimingPublished
import Proofs.BeeKEM.Security.GeneralWalletLog

namespace Proofs.BeeKEM.Security.OneUpdate

variable {P : Suite} {U : Type} {t : Tree U P}

theorem resolve_capacity (ht : t.Perfect) :
    t.resolve.length ≤ 2 ^ t.depth ∧ (t.space = true → t.resolve.length < 2 ^ t.depth) := by
  induction t with
  | node l r vs il ir =>
    obtain ⟨al,bl⟩ := il ht.1
    obtain ⟨ar,br⟩ := ir ht.2.1
    rw [← ht.2.2] at ar br
    have pos := Nat.pow_pos (by decide : 0 < 2) (n := l.depth)
    rw [Tree.depth, Nat.pow_succ, Tree.space, Bool.or_eq_true]
    match vs with
    | [_] =>
      simp only [Tree.resolve, List.length_cons, List.length_nil]
      omega
    | [] | _ :: _ :: _ =>
      simp only [Tree.resolve, List.length_append]
      constructor
      · omega
      rintro (v|v)
      · specialize bl v
        omega
      · specialize br v
        omega
  | _ => simp [Tree.resolve, Tree.space, Tree.depth]

variable [DecidableEq U]

theorem space_off_path {u : U} (ht : t.Perfect) (inside : t.Member u) (room : t.space = true) :
    ∃ j < t.depth, (siblingAt t u j).space = true := by
  induction t with
  | node l r vs il ir =>
    obtain ⟨p,hp⟩ := inside
    have he := ht.2.2
    rw [Tree.key] at hp
    rw [Tree.depth]
    rw [Tree.space, Bool.or_eq_true] at room
    cases found : l.key u with
    | none =>
      have hr : r.key u = some p := by simpa [found] using hp
      rcases room with h | h
      · exact ⟨l.depth, Nat.lt_succ_self _, by simp [siblingAt, found, h]⟩
      obtain ⟨j,hj,e⟩ := ir ht.2.1 ⟨p,hr⟩ h
      exact ⟨j, by omega, by simp [siblingAt, found, show j ≠ l.depth by omega, e]⟩
    | some a =>
      rcases room.symm with h | h
      · exact ⟨l.depth, Nat.lt_succ_self _, by simp [siblingAt, found, h]⟩
      obtain ⟨j,hj,e⟩ := il ht.1 ⟨a,found⟩ h
      exact ⟨j, by omega, by simp [siblingAt, found, hj.ne, e]⟩
  | _ => simp_all [Tree.Member, Tree.key, Tree.space]

theorem fit (N : Network U P) (s : View) {u : U} (inside : (N.materialize s).Member u) :
    ∃ j < (N.materialize s).depth, ∀ i < (N.materialize s).depth,
      (siblingAt (N.materialize s) u i).resolve.length + (if i = j then 1 else 0) ≤ 2 ^ i := by
  have ht := (materialize_fits N s).perfect
  obtain ⟨j,hj,sj⟩ := space_off_path ht inside (materialize_space N s)
  refine ⟨j,hj,fun i hi => ?_⟩
  obtain ⟨hs,hd⟩ := siblingAt_shape ht u hi
  have cap := resolve_capacity hs
  rw [hd] at cap
  by_cases eq : i = j
  · subst i
    simpa only [ite_true, Nat.add_one_le_iff] using (cap.2 sj)
  · simpa [eq] using cap.1

def Bare : Tree U P → Prop
  | .empty | .leaf .. => True
  | .tomb _ => False
  | .node a b vs => vs = [] ∧ Bare a ∧ Bare b

omit [DecidableEq U] in
theorem resolved (h : Bare t) : t.resolve.length = occupied t := by
  induction t with
  | node a b w ia ib =>
    obtain ⟨rfl, ha, hb⟩ := h
    simp [Tree.resolve, occupied, ia ha, ib hb]
  | tomb => contradiction
  | _ => rfl

theorem member (h : Bare t) (pos : 0 < occupied t) : ∃ x, t.Member x := by
  induction t with
  | node a b w ia ib =>
    rw [occupied] at pos
    by_cases pa : 0 < occupied a
    · obtain ⟨x,p,hp⟩ := ia h.2.1 pa
      exact ⟨x,p,by simp [Tree.key,hp]⟩
    obtain ⟨x,p,hp⟩ := ib h.2.2 (by omega)
    refine ⟨x,?_⟩
    cases e : a.key x with
    | none => exact ⟨p,by simp [Tree.key,e,hp]⟩
    | some q => exact ⟨q,by simp [Tree.key,e]⟩
  | leaf x p => exact ⟨x,p,by simp [Tree.key]⟩
  | tomb => contradiction
  | empty => exact (Nat.not_lt_zero _ pos).elim

theorem full (h : Bare t) (pt : t.Perfect) (n : occupied t = 2 ^ t.depth)
    (x : U) (i : Nat) (hi : i < t.depth) :
    (siblingAt t x i).resolve.length = 2 ^ i := by
  induction t with
  | node a b w ia ib =>
    obtain ⟨_,ha,hb⟩ := h
    obtain ⟨pa,pb,eq⟩ := pt
    rw [Tree.depth, Nat.pow_succ, occupied] at n
    rw [Tree.depth] at hi
    have ca := (capacity pa).1
    have cb := (capacity pb).1
    rw [← eq] at cb
    have ea : occupied a = 2 ^ a.depth := by omega
    have eb : occupied b = 2 ^ b.depth := by rw [← eq]; omega
    by_cases top : i = a.depth
    · subst i
      rw [siblingAt]
      split <;> simp [resolved ha, resolved hb, ea, eb, eq]
    · rw [siblingAt]
      split
      · simpa [top] using ib hb pb eb (by omega)
      · simpa [top] using ia ha pa ea (by omega)
  | _ => exact (Nat.not_lt_zero _ hi).elim

theorem atLayer (h : Bare t) (pt : t.Perfect) (ut : t.Unique)
    (n : occupied t + 1 = 2 ^ t.depth) (j : Nat) (hj : j < t.depth) :
    ∃ x, t.Member x ∧ (siblingAt t x j).resolve.length + 1 = 2 ^ j ∧
      ∀ i < t.depth, i ≠ j → (siblingAt t x i).resolve.length = 2 ^ i := by
  induction t with
  | node a b w ia ib =>
    obtain ⟨_,ha,hb⟩ := h
    obtain ⟨pa,pb,eq⟩ := pt
    obtain ⟨ua,ub,sep⟩ := ut
    rw [Tree.depth, Nat.pow_succ, occupied] at n
    rw [Tree.depth] at hj
    have ca := (capacity pa).1
    have cb := (capacity pb).1
    rw [← eq] at cb
    have pow : 0 < 2 ^ a.depth := Nat.pow_pos (by decide)
    by_cases top : j = a.depth
    · subst j
      by_cases al : occupied a + 1 = 2 ^ a.depth
      · obtain ⟨x,p,hp⟩ := member hb (by omega)
        have hx := (sep x).resolve_right (by simp [hp])
        refine ⟨x, ⟨p, by simp [Tree.key,hx,hp]⟩, by simp [siblingAt,hx,resolved ha,al], ?_⟩
        intro i hi ne
        rw [Tree.depth] at hi
        simpa only [siblingAt,hx,ite_true,ite_eq_right ne] using
          full hb pb (by rw [← eq]; omega) x i (by omega)
      obtain ⟨x,p,hp⟩ := member ha (by omega)
      have bl : occupied b + 1 = 2 ^ a.depth := by omega
      refine ⟨x, ⟨p, by simp [Tree.key,hp]⟩, by simp [siblingAt,hp,resolved hb,bl], ?_⟩
      intro i hi ne
      rw [Tree.depth] at hi
      simpa [siblingAt,hp,ne] using full ha pa (by omega) x i (by omega)
    · by_cases al : occupied a + 1 = 2 ^ a.depth
      · obtain ⟨x,⟨p,hp⟩,sp,other⟩ := ia ha pa ua al (by omega)
        refine ⟨x, ⟨p, by simp [Tree.key,hp]⟩, by simpa [siblingAt,hp,top] using sp, ?_⟩
        intro i hi ne
        rw [Tree.depth] at hi
        by_cases ei : i = a.depth
        · subst i
          simp [siblingAt,hp,resolved hb]
          omega
        simpa [siblingAt,hp,ei] using other i (by omega) ne
      obtain ⟨x,⟨p,hp⟩,sp,other⟩ := ib hb pb ub (by rw [← eq]; omega) (by omega)
      have hx := (sep x).resolve_right (by simp [hp])
      refine ⟨x, ⟨p, by simp [Tree.key,hx,hp]⟩, by simpa [siblingAt,hx,top] using sp, ?_⟩
      intro i hi ne
      rw [Tree.depth] at hi
      by_cases ei : i = a.depth
      · subst i
        simp [siblingAt,hx,resolved ha]
        omega
      simpa [siblingAt,hx,ei] using other i (by omega) ne
  | _ => exact (Nat.not_lt_zero _ hj).elim

omit [DecidableEq U] in
theorem vacant (n : Nat) : Bare (Tree.vacant (U := U) (P := P) n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨rfl,ih,ih⟩

omit [DecidableEq U] in
theorem grow (h : Bare t) : Bare t.grow := by
  rw [Tree.grow]
  split
  · exact h
  · exact ⟨rfl,h,vacant _⟩

omit [DecidableEq U] in
theorem fill (h : Bare t) (u : U) (p : P.PK) : Bare (t.fill u p) := by
  induction t with
  | node a b w ia ib =>
    rw [Tree.fill]
    split_ifs
    · exact ⟨rfl,h.2.1,ib h.2.2⟩
    · exact ⟨rfl,ia h.2.1,h.2.2⟩
    · exact h
  | tomb => contradiction
  | _ => trivial

inductive Chain : Tree U P → Nat → Prop where
  | init (u : U) (p : P.PK) : Chain (Tree.createGroup u p) 1
  | step {a : Tree U P} {n : Nat} (hist : Chain a n) {v : U} (absent : a.key v = none)
      (p : P.PK) : Chain (a.addMember v p) (n+1)

theorem after {n : Nat} (c : Chain t n) :
    Bare t ∧ t.Unique ∧ Fits t n ∧ occupied t = n := by
  induction c with
  | init u p =>
    exact ⟨⟨rfl, trivial, trivial⟩, by simp [Tree.createGroup,Tree.Unique,Tree.Apart,Tree.key],
      Fits.create _ _, rfl⟩
  | step _ absent p ih =>
    obtain ⟨h,u,f,e⟩ := ih
    exact ⟨grow (fill (grow h) _ _), Tree.unique_add u absent _, f.add _ _,
      by rw [occupied_add,e]⟩

theorem chainAt {n d : Nat} (c : Chain t n) (eq : n + 1 = 2 ^ d)
    (j : Nat) (hj : j < d) :
    t.depth = d ∧ ∃ x, t.Member x ∧ (siblingAt t x j).resolve.length + 1 = 2 ^ j ∧
      ∀ i < d, i ≠ j → (siblingAt t x i).resolve.length = 2 ^ i := by
  obtain ⟨h,u,f,e⟩ := after c
  have depth : t.depth = d := by rw [f.height,e,eq,Nat.clog_pow 2 d (by decide : 1 < 2)]
  subst d
  exact ⟨rfl,atLayer h f.perfect u (by rw [e,eq]) j hj⟩

theorem dominates (N : Network U P) (s : View) {u : U}
    (inside : (N.materialize s).Member u) {n : Nat} (c : Chain t n)
    (eq : n + 1 = 2 ^ (N.materialize s).depth) :
    t.depth = (N.materialize s).depth ∧
      ∃ x, t.Member x ∧ ∀ i < t.depth,
        (siblingAt (N.materialize s) u i).resolve.length ≤
          (siblingAt t x i).resolve.length := by
  obtain ⟨j,hj,cap⟩ := fit N s inside
  obtain ⟨dep,x,mem,main,other⟩ := chainAt c eq j hj
  refine ⟨dep,x,mem,fun i hi => ?_⟩
  rw [dep] at hi
  specialize cap i hi
  by_cases test : i = j
  · subst i
    rw [ite_eq_left rfl] at cap
    omega
  rw [ite_eq_right test] at cap
  rw [other i hi test]
  simpa only [Nat.add_zero] using cap

end Proofs.BeeKEM.Security.OneUpdate

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m k c r : Nat} {g : DAG} {qs front back : List (Query (User m))}
  {x : User m} {s : View} {P : Suite} {v : BeeKEM.Sample (User m) P}

theorem target_not_retained (aligned : Roster.Aligned v g qs) (sub : s ⊆ v.seen)
    (leak : AtLeak g qs x s front back r) (log : EntryLog g qs) (safe : BeePred g k qs)
    (pt : Checkpoint qs c) (sent : Query.update x c ∈ front) (up : Query.update x c ∈ qs) :
    c+1 ∉ (Retention.last k).keep (v.net.issued s x) := by
  intro within
  have lt := (mem_newest (issued_of_kept within)).mp within
  rw [aligned.issued_after sub c] at lt
  exact lt.not_ge (leak.published_rotation log safe pt
    (leak.prior_update pt ⟨x,sent⟩) (Finset.mem_insert_self _ _) up).2

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
