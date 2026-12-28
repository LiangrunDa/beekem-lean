module

public import Mathlib.Data.List.Perm.Subperm
public import Proofs.BeeKEM.Security.GeneralHeaderBatch
public import Proofs.BeeKEM.Security.LivePublicProjection
public import Proofs.BeeKEM.Security.GeneralCurrentPeers
public import Proofs.BeeKEM.Security.SelectLevelsReentryCurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.GreedyPool

variable {A B : Type} (f : A → B) {pool ds : List A} {ps : List B}

theorem cover (unique : ds.Nodup) (sub : ds ⊆ pool) (aligned : ds.map f = ps) :
    ps.Subperm (pool.map f) := by
  subst ps
  obtain ⟨l, perm, incl⟩ := unique.subperm sub
  exact ⟨l.map f, perm.map f, incl.map f⟩

variable [DecidableEq A] [DecidableEq B]

def pick : List A → List B → Option (List A)
  | _, [] => some []
  | available, p :: rest =>
    match available.find? (fun a ↦ decide (f a = p)) with
    | none => none
    | some a => (pick (available.erase a) rest).map (a :: ·)

omit [DecidableEq B] in

theorem take_head {p : B} {a : A} (mem : a ∈ pool) (key : f a = p)
    (matchable : (p :: ps).Subperm (pool.map f)) :
    ps.Subperm ((pool.erase a).map f) := by
  have rearrange := (List.perm_cons_erase mem).map f
  rw [List.map_cons, key] at rearrange
  exact (List.subperm_cons p).mp (matchable.trans rearrange.subperm)

theorem success (unique : pool.Nodup) (matchable : ps.Subperm (pool.map f)) :
    ∃ out, pick f pool ps = some out ∧ out.Nodup ∧ out ⊆ pool ∧ out.map f = ps := by
  induction ps generalizing pool with
  | nil => exact ⟨[], rfl, by simp, by simp, rfl⟩
  | cons p ps ih =>
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp (matchable.subset List.mem_cons_self)
    have found : (pool.find? (fun a ↦ decide (f a = p))).isSome =
        true := List.find?_isSome.mpr ⟨d, hd, by simp [eq]⟩
    obtain ⟨a, get⟩ := Option.isSome_iff_exists.mp found
    have amem := List.mem_of_find?_eq_some get
    have akey : f a = p := by simpa using List.find?_some get
    obtain ⟨out, done, nd, sub, aligned⟩ :=
      ih (unique.erase a) (take_head f amem akey matchable)
    refine ⟨a :: out, ?_, List.nodup_cons.mpr ⟨?_, nd⟩, ?_, ?_⟩
    · simp [pick, get, done]
    · exact fun h ↦ unique.not_mem_erase (sub h)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | prev
      · exact amem
      exact List.mem_of_mem_erase (sub prev)
    · rw [List.map_cons, akey, aligned]

theorem from_witness (unique : pool.Nodup) (good : ds.Nodup) (sub : ds ⊆ pool)
    (aligned : ds.map f = ps) :
    ∃ out, pick f pool ps = some out ∧ out.Nodup ∧ out ⊆ pool ∧ out.map f = ps :=
  success f unique (cover f good sub aligned)

end Proofs.BeeKEM.Security.GreedyPool

namespace Proofs.BeeKEM.Security.PathOwners

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P} {s all : View}
  {K : Keys P} {ops : ℕ → Action U P} {t l r : Tree U P}
  {p q : P.PK} {x y u : U} {i j : ℕ}

def Own (N : Network U P) (all : View) (p : P.PK) (x : U) : Prop :=
  HasPersonal N all x p ∨ ∃ i ∈ all, (N.msg i).Rotates x ∧ ∃ d, Layer N i d p

def Apart (N : Network U P) (all : View) (p q : P.PK) : Prop :=
  p ≠ q ∧ ∀ x, Own N all p x → ¬ Own N all q x

theorem own_unique (sep : SeparatedKeys N ops all)
    (a : Own N all p x) (b : Own N all p y) : x = y := by
  rcases a with ⟨i, hi, hx⟩ | ⟨i, hi, ax, d, hx⟩ <;>
    rcases b with ⟨j, hj, hy⟩ | ⟨j, hj, ay, e, hy⟩
  · exact sep.owner x y i j p hi hj hx hy
  · cases sep.layer p j e (.person x i) ⟨hj, hy⟩ ⟨hi, hx⟩
  · cases sep.layer p i d (.person y j) ⟨hi, hx⟩ ⟨hj, hy⟩
  · obtain ⟨rfl, rfl⟩ := Slot.layer.inj
      (sep.layer p i d (.layer j e) ⟨hi, hx⟩ ⟨hj, hy⟩)
    cases h : N.msg i <;> simp [h, Message.Rotates] at ax ay
    exact ax.trans ay.symm

theorem inside (sub : s ⊆ all) (idx : Indexed N all t) (cur : CurrentVersions N s t)
    (mem : p ∈ t.resolve) : ∃ x, t.key x ≠ none ∧ Own N all p x := by
  obtain ⟨x, q, key, alt⟩ := cur.resolved idx.unique mem
  refine ⟨x, by simp [key], ?_⟩
  rcases alt with rfl | ⟨_, i, last, d, layer⟩
  · exact .inl (idx.owner x _ key)
  exact .inr ⟨i, sub last.1, last.2.1, d, layer⟩

theorem different (sub : s ⊆ all) (sep : SeparatedKeys N ops all) (apart : l.Apart r)
    (il : Indexed N all l) (ir : Indexed N all r)
    (cl : CurrentVersions N s l) (cr : CurrentVersions N s r)
    (mp : p ∈ l.resolve) (mq : q ∈ r.resolve) : Apart N all p q := by
  obtain ⟨x, hx, ox⟩ := inside sub il cl mp
  obtain ⟨y, hy, oy⟩ := inside sub ir cr mq
  have ne : x ≠ y := by
    intro e
    subst y
    exact hy ((apart x).resolve_left hx)
  constructor
  · intro e
    subst q
    exact ne (own_unique sep ox oy)
  exact fun _ px qx ↦ ne ((own_unique sep ox px).trans (own_unique sep qx oy))

theorem resolve (sub : s ⊆ all) (sep : SeparatedKeys N ops all)
    (idx : Indexed N all t) (cur : CurrentVersions N s t) :
    t.resolve.Pairwise (Apart N all) := by
  induction t with
  | node l r vs il ir =>
    have both : (l.resolve ++ r.resolve).Pairwise (Apart N all) :=
      List.pairwise_append.mpr ⟨il idx.left cur.1, ir idx.right cur.2.1,
        fun _ hp _ hq ↦ different sub sep idx.unique.2.2 idx.left idx.right cur.1 cur.2.1 hp hq⟩
    match vs with
    | [] | _ :: _ :: _ => exact both
    | [v] => exact List.pairwise_singleton _ _
  | leaf => exact List.pairwise_singleton _ _
  | _ => exact .nil

theorem sibling_index (idx : Indexed N all t) (u : U) (j : ℕ) :
    Indexed N all (siblingAt t u j) := by
  induction t with
  | node l r vs il ir =>
    rw [siblingAt]
    split_ifs
    · exact idx.left
    · exact ir idx.right
    · exact idx.right
    · exact il idx.left
  | _ => exact ⟨by trivial, fun _ _ h ↦ by contradiction, by trivial⟩

theorem missing (uni : t.Unique) (hx : t.key x = none) (u : U) (j : ℕ) :
    (siblingAt t u j).key x = none := by
  by_contra ne
  obtain ⟨p, key⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr ne)
  cases hx.symm.trans (Sibling.key uni key).2

theorem siblings (uni : t.Unique) (u : U) (ne : i ≠ j) :
    (siblingAt t u i).Apart (siblingAt t u j) := by
  induction t with
  | node l r vs il ir =>
    intro x
    rw [siblingAt, siblingAt]
    split_ifs with empty ei ej ej ei ej ej
    · exact (ne (ei.trans ej.symm)).elim
    · exact (uni.2.2 x).imp_right (fun h ↦ missing uni.2.1 h _ _)
    · exact (uni.2.2 x).symm.imp_left (fun h ↦ missing uni.2.1 h _ _)
    · exact ir uni.2.1 x
    · exact (ne (ei.trans ej.symm)).elim
    · exact (uni.2.2 x).symm.imp_right (fun h ↦ missing uni.1 h _ _)
    · exact (uni.2.2 x).imp_left (fun h ↦ missing uni.1 h _ _)
    · exact il uni.1 x
  | _ => exact fun _ ↦ .inl rfl

def collected (t : Tree U P) (u : U) : List P.PK :=
  (List.range t.depth).flatMap fun j ↦ (siblingAt t u j).resolve

theorem path (sub : s ⊆ all) (sep : SeparatedKeys N ops all)
    (idx : Indexed N all t) (cur : CurrentVersions N s t) (u : U) :
    (collected t u).Pairwise (Apart N all) := by
  refine List.pairwise_flatMap.mpr ⟨fun j _ ↦
    resolve sub sep (sibling_index idx u j) (cur.sibling idx.unique u j).1, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne ?_
  intro i _ j _ ne p hp q hq
  exact different sub sep (siblings idx.unique u ne)
    (sibling_index idx u i) (sibling_index idx u j)
    (cur.sibling idx.unique u i).1 (cur.sibling idx.unique u j).1 hp hq

theorem materialized (honest : N.Honest K ops all) (sep : SeparatedKeys N ops all)
    (sub : s ⊆ all) (u : U) :
    (collected (N.materialize s) u).Pairwise (Apart N all) :=
  path sub sep (materialize_indexed honest sub) (materialize_current honest sub) u

def allPeers (t : Tree U P) (u : U) (τ : Tape P) : List P.PK :=
  (List.range t.depth).flatMap (layerPeers t u τ)

variable {c : ℕ} {τ : Tape P}

theorem real_or_spare (mem : p ∈ layerPeers t u τ i) :
    p ∈ (siblingAt t u i).resolve ∨ p = τ.dummy (i+1) := by
  unfold layerPeers Version.targets at mem
  split at mem
  · exact .inr (List.mem_singleton.mp mem)
  exact .inl mem

theorem with_spares (closed : N.dag.Closed all) (honest : N.Honest K ops all)
    (sep : SeparatedKeys N ops all) (hc : c ∈ all) (sent : ops c = .update u τ) :
    (allPeers (N.materialize (N.dag.past c)) u τ).Nodup := by
  let t := N.materialize (N.dag.past c)
  have sub := closed c hc
  have cur := materialize_current honest sub
  have idx := materialize_indexed honest sub
  have cut := materialized honest sep sub u
  obtain ⟨one, two⟩ := List.pairwise_flatMap.mp cut
  have unspare {i j : ℕ} {p : P.PK} (hi : i ∈ List.range t.depth)
      (hp : p ∈ (siblingAt t u j).resolve) : τ.dummy (i+1) ≠ p := by
    intro eq
    subst p
    have fail := sep.spare hc u τ sent (i+1) (Nat.succ_pos _) (List.mem_range.mp hi)
    obtain ⟨x, _, own⟩ := inside sub (sibling_index idx u j) (cur.sibling idx.unique u j).1 hp
    rcases own with personal | ⟨e, he, _, d, layer⟩
    · exact fail (.inl ⟨x, personal⟩)
    exact fail (.inr (layer.internal he))
  have diff {i j : ℕ} (hi : i ∈ List.range t.depth) (hj : j ∈ List.range t.depth)
      (ne : i ≠ j) : τ.dummy (i+1) ≠ τ.dummy (j+1) := by
    intro eq
    have same := sep.dummy _ c (i+1) (.spare c (j+1))
      ⟨hc, u, τ, sent, Nat.succ_pos _, List.mem_range.mp hi, rfl⟩
      ⟨hc, u, τ, sent, Nat.succ_pos _, List.mem_range.mp hj, eq.symm⟩
    exact ne (Nat.succ.inj (Slot.spare.inj same).2)
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro i hi
    unfold layerPeers Version.targets
    split
    · exact List.pairwise_singleton _ _
    exact (one i hi).imp fun h ↦ h.1
  · refine (two.and List.nodup_range).imp_of_mem ?_
    intro i j hi hj cross p hp q hq
    rcases real_or_spare hp with rp | rfl <;> rcases real_or_spare hq with rq | rfl
    · exact (cross.1 p rp q rq).1
    · exact (unspare hj rp).symm
    · exact unspare hi rq
    exact diff hi hj cross.2

private theorem lift_addresses {A B : Type} (f : A → B) (ps : List B)
    (inside : ∀ p ∈ ps, ∃ a, f a = p) : ∃ ds, List.map f ds = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨a, rfl⟩ := inside p List.mem_cons_self
    obtain ⟨ds, rfl⟩ := ih (fun b hb ↦ inside b (List.mem_cons_of_mem _ hb))
    exact ⟨a :: ds, rfl⟩

open Live.Wide

variable {m Q h : ℕ} {hh : 0 < h} {z : Draw P m Q h} {v : BeeKEM.Sample (User m) P}
  {a : User m}

theorem projected {g : Live.Group (User m) P}
    (alloc : Origin.Allocated hh z g.whole) (inj : Function.Injective (table z)) (a : User m) :
    (collected (g.project.tree a) a).Pairwise (Apart g.whole.net g.whole.seen) :=
  materialized g.whole.honest (Select.Levels.TracePlan.separated_keys alloc inj) (g.sub a) a

theorem addresses (alloc : Origin.Allocated hh z v) (inj : Function.Injective (table z))
    (hc : c ∈ v.seen) (sent : v.ops c = .update a τ) :
    ∃! ds : List (Address m Q h),
      ds.map (table z) = allPeers (v.net.materialize (v.net.dag.past c)) a τ ∧ ds.Nodup := by
  have sep := Select.Levels.TracePlan.separated_keys alloc inj
  have uniq := with_spares v.closed v.honest sep hc sent
  obtain ⟨ds, hm⟩ := lift_addresses (table z)
      (allPeers (v.net.materialize (v.net.dag.past c)) a τ) (by
    intro p hp
    obtain ⟨j, hj, mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨src, hs⟩ := peer_origin v.closed v.honest hc mem
    obtain ⟨d, _, eq⟩ := alloc.lookup (hs.issued v.closed hc sent (List.mem_range.mp hj))
    exact ⟨d, eq⟩)
  refine ⟨ds, ⟨hm, List.Nodup.of_map (table z) (hm.symm ▸ uniq)⟩, ?_⟩
  exact fun ds' hds' ↦ List.map_injective_iff.mpr inj (hds'.1.trans hm.symm)

theorem single_row (pair : Apart N all p q) (hi : i ∈ all)
    (writer : (N.msg i).Rotates x) {d e : ℕ} (one : Layer N i d p) (two : Layer N i e q) :
    False :=
  pair.2 x (.inr ⟨i, hi, writer, d, one⟩) (.inr ⟨i, hi, writer, e, two⟩)

theorem witness (honest : N.Honest K ops all) (sub : s ⊆ all)
    (mem : p ∈ collected (N.materialize s) u) :
    ∃ x, x ≠ u ∧ (N.materialize s).key x ≠ none ∧ Own N all p x := by
  obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp mem
  have idx := materialize_indexed honest sub
  have cur := (materialize_current honest sub).sibling idx.unique u j
  obtain ⟨x, ne, own⟩ := inside sub (sibling_index idx u j) cur.1 hm
  obtain ⟨q, hx⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr ne)
  obtain ⟨other, key⟩ := Sibling.key idx.unique hx
  exact ⟨x, other, by simp [key], own⟩

theorem length_bound [Fintype U] (honest : N.Honest K ops all)
    (sep : SeparatedKeys N ops all) (sub : s ⊆ all) (u : U) :
    (collected (N.materialize s) u).length + 1 ≤ Fintype.card U := by
  classical
  let ps := collected (N.materialize s) u
  let user (p : P.PK) := if h : p ∈ ps then (witness honest sub h).choose else u
  have spec (p : P.PK) (h : p ∈ ps) : user p ≠ u ∧ Own N all p (user p) := by
    unfold user
    rw [dite_eq_left h]
    exact ⟨(witness honest sub h).choose_spec.1, (witness honest sub h).choose_spec.2.2⟩
  have nodup : (u :: ps.map user).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.pairwise_map.mpr ?_⟩
    · intro h
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
      exact (spec p hp).1 eq
    refine (materialized honest sep sub u).imp_of_mem ?_
    intro p q hp hq apart eq
    exact apart.2 _ (spec p hp).2 (eq.symm ▸ (spec q hq).2)
  simpa only [List.length_cons, List.length_map, ps] using nodup.length_le_card

theorem stable {M : Network U P}
    (same : Live.Unchanged (Live.Header.net id N) (Live.Header.net id M) s)
    (u : U) (τ : Tape P) :
    allPeers (M.materialize s) u τ = allPeers (N.materialize s) u τ := by
  have he : Live.Header.tree id (M.materialize s) = Live.Header.tree id (N.materialize s) := by
    rw [Live.Header.materialize Function.injective_id, Live.Header.materialize Function.injective_id]
    exact same.materialize
  have depth : (M.materialize s).depth = (N.materialize s).depth := by
    simpa only [Live.Header.depth] using congrArg Tree.depth he
  unfold allPeers
  rw [depth]
  refine List.flatMap_congr fun j _ ↦ ?_
  have hh := congrArg Tree.resolve (congrArg (fun t ↦ siblingAt t u j) he)
  simp only [Live.Header.sibling, Live.Header.resolve, List.map_id_fun, id_eq] at hh
  rw [layerPeers, layerPeers, hh]

open IdealSecret

variable {n : ℕ} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Live.Transform (Draw P m Q h) n) (κ : ℕ) (z : Draw P m Q h)
  (y : ℕ → Bits n) (w : ℕ → Bool) (B : Player P n m)

local notation "Y" => Live.Data.derivedFinal (generate m Q h hh K e) f B κ w (z,y)

theorem derived (limit : Game.QueryBound B (Q+1)) (room : Nat.clog 2 (Q+2) < h)
    (inj : Function.Injective (table z)) (hc : c ∈ (Y).seen) (sent : (Y).ops c = .update a τ) :
    ∃! ds : List (Address m Q h),
      ds.map (table z) = allPeers ((Y).net.materialize ((Y).net.dag.past c)) a τ ∧ ds.Nodup :=
  addresses (Select.allocated_derived hh K e f κ z y w B limit room) inj hc sent

end Proofs.BeeKEM.Security.PathOwners

namespace Proofs.BeeKEM.Security.PathOwners
open Live Live.Wide Live.Wide.Origin
variable {P : Suite} {m q h c : ℕ} {hh : 0 < h}
  {v : BeeKEM.Sample (User m) P} {z : Draw P m q h}
  {a b : User m} {d : Address m q h} {p : P.PK}
  {t : Tree (User m) P}

def PlaceOwner (v : BeeKEM.Sample (User m) P) (c : Nat)
    (a : User m) (d : Address m q h) : Prop :=
  d = Live.Wide.init a ∨ ∃ i ∈ v.net.dag.past c, (v.net.msg i).Rotates a ∧
    ∃ j, d = focus (Repeated.slot q i) j

theorem PlaceOwner.unique (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (ha : PlaceOwner v c a d) (hb : PlaceOwner v c b d) : a = b := by
  rcases ha with rfl|⟨i,hi,ra,l,rfl⟩ <;> rcases hb with eq|⟨j,hj,rb,k,eq⟩
  · exact Sum.inl.inj eq
  · contradiction
  · contradiction
  obtain rfl := alloc.bound.same (v.closed _ mem hi) (v.closed _ mem hj)
    (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).1
  cases msg : v.net.msg i <;> simp [msg,Message.Rotates] at ra rb
  exact ra.trans rb.symm

theorem address_of_own (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (who : Own v.net (v.net.dag.past c) p a) :
    ∃ d : Address m q h, table z d = p ∧ PlaceOwner v c a d := by
  rcases who with ⟨j,hj,e⟩ | ⟨i,hi,rot,k,spec⟩
  · refine ⟨_,(alloc.leaf _ _ _ (issued_subset _ _ (v.closed _ mem) hj) e).symm,?_⟩
    cases ent : Archive.entry v.net j with
    | none => exact .inl rfl
    | some i =>
      obtain rfl := Archive.entry_some ent
      obtain ⟨hi,add|rot⟩ := issued_succ_iff.mp hj
      · cases msg : v.net.msg i <;>
          simp [msg, Message.Adds, Archive.entry, Network.isUpdate] at ent add
      · exact .inr ⟨i,hi,rot,_,rfl⟩
  obtain ⟨d,loc,key⟩ := alloc.lookup (a := .layer i k) (p := p) ⟨v.closed c mem hi,spec⟩
  refine ⟨d,key,.inr ⟨i,hi,rot,?_⟩⟩
  simp only [place] at loc
  split at loc
  · exact ⟨_,(Option.some.inj loc).symm⟩
  contradiction

def Covers (v : BeeKEM.Sample (User m) P) (c : Nat) (z : Draw P m q h)
    (ps : List P.PK) (live : User m → Prop) : Prop :=
  ∃ ds : List (Address m q h), ds.map (table z) = ps ∧ ds.Nodup ∧
    ∀ d ∈ ds, ∃ a, PlaceOwner v c a d ∧ live a

theorem Covers.add (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    {ps qs : List P.PK} {L R T : User m → Prop}
    (l : Covers v c z ps L) (r : Covers v c z qs R)
    (apart : ∀ a, L a → R a → False) (ol : ∀ a, L a → T a) (or : ∀ a, R a → T a) :
    Covers v c z (ps ++ qs) T := by
  obtain ⟨ds,hd,nd,wd⟩ := l
  obtain ⟨es,he,ne,we⟩ := r
  refine ⟨ds ++ es,by rw [List.map_append,hd,he],
    List.pairwise_append.mpr ⟨nd,ne,?_⟩,?_⟩
  · rintro d h1 _ h2 rfl
    obtain ⟨a,oa,ha⟩ := wd d h1
    obtain ⟨b,ob,hb⟩ := we d h2
    obtain rfl := PlaceOwner.unique alloc mem oa ob
    exact apart a ha hb
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨a,oa,ha⟩ := wd d h1
      exact ⟨a,oa,ol a ha⟩
    obtain ⟨a,oa,ha⟩ := we d h2
    exact ⟨a,oa,or a ha⟩

theorem coverRes (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (idx : Indexed v.net (v.net.dag.past c) t)
    (cur : CurrentVersions v.net (v.net.dag.past c) t) :
    Covers v c z t.resolve (fun x => t.key x ≠ none) := by
  induction t with
  | empty | tomb => exact ⟨[],rfl,.nil,by simp⟩
  | leaf x p =>
    obtain ⟨d,key,src⟩ := address_of_own alloc mem
      (a:=x) (p:=p) (.inl (idx.owner x p (by simp [Tree.key])))
    refine ⟨[d],by simp [key,Tree.resolve],by simp,?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨x,src,by simp [Tree.key]⟩
  | node l r w il ir =>
    have both : Covers v c z (l.resolve ++ r.resolve)
        (fun x => (Tree.node l r w).key x ≠ none) := by
      apply Covers.add alloc mem (il idx.left cur.1) (ir idx.right cur.2.1)
      · exact fun x a b => b ((idx.unique.2.2 x).resolve_left a)
      · intro x a
        cases e : l.key x <;> simp [Tree.key,e] at a ⊢
      · intro x b
        cases e : l.key x <;> simp [Tree.key,e,b]
    match w with
    | [] | _ :: _ :: _ => exact both
    | [ver] =>
      obtain ⟨x,hx,own⟩ := inside (Finset.Subset.refl _) idx cur (p:=ver.pk)
        (by simp [Tree.resolve])
      obtain ⟨d,key,src⟩ := address_of_own alloc mem own
      refine ⟨[d],by simp [key,Tree.resolve],by simp,?_⟩
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨x,src,hx⟩

theorem coverLayers (alloc : Allocated hh z v) (mem : c ∈ v.seen)
    (idx : Indexed v.net (v.net.dag.past c) t)
    (cur : CurrentVersions v.net (v.net.dag.past c) t)
    (u : User m) (js : List Nat) (nd : js.Nodup) :
    Covers v c z (js.flatMap (fun i => (siblingAt t u i).resolve))
      (fun x => ∃ i ∈ js, (siblingAt t u i).key x ≠ none) := by
  induction js with
  | nil => exact ⟨[],rfl,.nil,by simp⟩
  | cons i js ih =>
    obtain ⟨out,rem⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply Covers.add alloc mem
      (coverRes alloc mem (sibling_index idx u i) (cur.sibling idx.unique u i).1) (ih rem)
    · rintro x hx ⟨j,hj,key⟩
      have ne : i ≠ j := fun e => out (e.symm ▸ hj)
      exact key ((siblings idx.unique u ne x).resolve_left hx)
    · exact fun x hx => ⟨i,List.mem_cons_self,hx⟩
    · rintro x ⟨j,hj,key⟩
      exact ⟨j,List.mem_cons_of_mem _ hj,key⟩

def OldPool (q h : Nat) (c : Nat) (d : Address m q h) : Prop :=
  (∃ x, d = Live.Wide.init x) ∨
  ∃ i < Repeated.slot q c, ∃ j, d = focus i j

theorem oldAddresses (alloc : Allocated hh z v) (mem : c ∈ v.seen) (u : User m) :
    ∃ ds : List (Address m q h),
      ds.map (table z) = collected (v.net.materialize (v.net.dag.past c)) u ∧
      ds.Nodup ∧ ∀ d ∈ ds, OldPool q h c d := by
  have hh0 : v.net.Honest v.keys v.ops (v.net.dag.past c) :=
    fun i hi => v.honest i (v.closed c mem hi)
  obtain ⟨ds,hit,nd,spec⟩ := coverLayers alloc mem
    (materialize_indexed hh0 (Finset.Subset.refl _))
    (materialize_current hh0 (Finset.Subset.refl _)) u
    (List.range (v.net.materialize (v.net.dag.past c)).depth) List.nodup_range
  refine ⟨ds,hit,nd,?_⟩
  intro d hd
  obtain ⟨x,atX,_⟩ := spec d hd
  rcases atX with key | ⟨i,hi,_,j,loc⟩
  · exact .inl ⟨x,key⟩
  exact .inr ⟨_,alloc.bound.before (v.closed c mem hi) mem (v.net.dag.ranked hi),j,loc⟩

theorem greedyAddresses (alloc : Allocated hh z v) (mem : c ∈ v.seen) (u : User m)
    (pool : List (Address m q h)) (nd : pool.Nodup)
    (covers : ∀ d, OldPool q h c d → d ∈ pool) :
    let ps := collected (v.net.materialize (v.net.dag.past c)) u
    ∃ out, GreedyPool.pick (table z) pool ps = some out ∧
      out.Nodup ∧ out ⊆ pool ∧ out.map (table z) = ps := by
  obtain ⟨ds,hit,good,src⟩ := oldAddresses alloc mem u
  exact GreedyPool.from_witness _ nd good (fun d hd ↦ covers d (src d hd)) hit

def inOld (c : ℕ) : Address m q h → Bool
  | .inl _ => true
  | .inr (.inl _) => false
  | .inr (.inr (i, _)) => decide (i < Repeated.slot q c)

def oldList (m q h c : ℕ) : List (Address m q h) :=
  ((List.finRange (count m q h)).map (code m q h).symm).filter (inOld c)

theorem oldList_nd (m q h c : ℕ) : (oldList m q h c).Nodup :=
  ((List.nodup_finRange _).map (code m q h).symm.injective).filter _

theorem oldList_mem : d ∈ oldList m q h c ↔ OldPool q h c d := by
  have all : d ∈ (List.finRange (count m q h)).map (code m q h).symm :=
    List.mem_map.mpr ⟨code m q h d, List.mem_finRange _, by simp⟩
  rw [oldList, List.mem_filter, and_iff_right all]
  rcases d with x | ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp [OldPool,inOld,Live.Wide.init,focus]

open IdealSecret

variable {n : ℕ} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Live.Transform (Draw P m q h) n) (κ : ℕ) (z : Draw P m q h)
  (y : ℕ → Bits n) (w : ℕ → Bool) (B : Player P n m)
local notation "Y" => Live.Data.derivedFinal (generate m q h hh K e) f B κ w (z,y)

theorem derivedGreedy (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (mem : c ∈ (Y).seen) (u : User m) :
    let ps := collected ((Y).net.materialize ((Y).net.dag.past c)) u
    ∃ out, GreedyPool.pick (table z) (oldList m q h c) ps = some out ∧
      out.Nodup ∧ out ⊆ oldList m q h c ∧ out.map (table z) = ps :=
  greedyAddresses (Select.allocated_derived hh K e f κ z y w B limit room) mem u
    (oldList m q h c) (oldList_nd ..) (fun _ hd ↦ oldList_mem.mpr hd)

end Proofs.BeeKEM.Security.PathOwners
