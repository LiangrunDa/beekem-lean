module

public import Proofs.BeeKEMVariants.D1.History.Birth
public import Proofs.BeeKEMVariants.D1.Protocol.Threshold
public import Proofs.BeeKEMVariants.D1.Protocol.Recovery

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

def key (g : Variants.C1.History (Fin M)) (s : View) (x : Fin M) : ℕ ×ₗ Fin M :=
  toLex (Threshold.tau g.dag g.event s x, x)

def ordered (g : Variants.C1.History (Fin M)) (s : View) : List (Fin M) :=
  (((members g s).image (key g s)).sort (· ≤ ·)).map fun z ↦ (ofLex z).2

theorem ordered_mem (s : View) (x : Fin M) :
    x ∈ ordered g s ↔ Active g.dag g.event s x := by
  simp only [ordered,List.mem_map,Finset.mem_sort,Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y,mem,rfl⟩, eq⟩
    exact (show y = x from eq) ▸ (mem_members.mp mem)
  intro act
  exact ⟨_,⟨x,mem_members.mpr act,rfl⟩,rfl⟩

theorem ordered_distinct (s : View) : (ordered g s).Nodup := by
  unfold ordered
  apply List.Nodup.map_on _ (Finset.sort_nodup _ _)
  intro x hx y hy eq
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx)
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hy)
  exact congrArg (key g s) (show a = b from eq)

def listAt (g : Variants.C1.History (Fin M)) (s : View) : List ℕ :=
  (ordered g s).map fun x ↦ (latest g.event s x).getD 0

theorem listAt_spec (s : View) : (listAt g s).Nodup ∧ (listAt g s).toFinset = roster g s := by
  have hit (x : Fin M) (hx : x ∈ ordered g s) :
      address g s x = some ((latest g.event s x).getD 0) := by
    obtain ⟨i,h⟩ := address_exists.mpr ((ordered_mem s x).mp hx)
    rw [(address_iff.mp h).2,h]
    rfl
  constructor
  · exact (ordered_distinct _).map_on fun x hx y hy eq ↦
      address_unique (hit x hx) ((hit y hy).trans (congrArg some eq.symm))
  ext i
  rw [listAt,List.mem_toFinset,List.mem_map,mem_roster]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hit x hx⟩
  rintro ⟨x, hx⟩
  have mem := (ordered_mem s x).mpr (address_iff.mp hx).1
  exact ⟨x,mem,Option.some.inj ((hit x mem).symm.trans hx)⟩

structure Version (Q M : ℕ) where
  n : ℕ
  nodes : Layout (Symbol Q M)
  dirty : Finset ℕ

abbrev Book (Q M : ℕ) := ℕ → Version Q M

def blank (Q M : ℕ) : Version Q M := ⟨0, fun _ ↦ .leaf (tag Q M 0), ∅⟩

def Version.ok (v : Version Q M) (s : View) :=
  Roster.Fits (tag Q M) s v.n v.nodes

def reset (q : Fin Q) (g : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M)) :
    Version Q M :=
  let xs := listAt (g.publish a) (post g a)
  ⟨xs.length, Roster.rebuild (tag Q M) (names M q) xs, parents xs.length⟩

theorem reset_ok : (reset q g a).ok (after g a) :=
  Roster.Fits.rebuild_list _ _ (listAt_spec _).1 (listAt_spec _).2

inductive Change where
  | keep
  | grow
  | replace (v : ℕ)
  | shrink (v : ℕ)

def find (v : Version Q M) (j : ℕ) : ℕ :=
  (D1Recovery.scan (tag Q M) v.n v.nodes j).getD 0

theorem find_at {v : Version Q M} {j i : ℕ} {s : View} (h : v.ok s)
    (hi : i ∈ leaves v.n) (eq : v.nodes i = .leaf (tag Q M j)) :
    find v j = i := by
  rw [find,(D1Recovery.scan_correct h j i).mpr ⟨hi,eq⟩]
  rfl

def action (g : Variants.C1.History (Fin M)) (v : Version Q M) :
    Variants.C1.Event (Fin M) → Change
  | .join _ => .grow
  | .grant .. => .keep
  | .update x => .replace (find v ((address g (g.inbox x) x).getD 0))
  | .remove y x => (address g (g.inbox y) x).elim .keep fun j ↦ .shrink (find v j)

def edit (q : Fin Q) (j : ℕ) (v : Version Q M) : Change → Version Q M
  | .keep => { v with dirty := ∅ }
  | .grow => ⟨v.n+1,Heap.grow v.nodes v.n (tag Q M j) (names M q),addPath v.n⟩
  | .replace i => ⟨v.n,Heap.rotate v.nodes v.n i (tag Q M j) (names M q),path i⟩
  | .shrink i => ⟨v.n-1,Heap.shrink v.nodes v.n i (names M q),removePath v.n i⟩

def Legal (n : ℕ) : Change → Prop
  | .keep | .grow => True
  | .replace i | .shrink i => i ∈ leaves n

theorem edit_ok (q : Fin Q) (p : Permit g creator r a)
    {v : Version Q M} (h : v.ok (roster g (g.inbox a.author))) :
    (edit q g.rank v (action g v a)).ok (after g a) ∧ Legal v.n (action g v a) := by
  unfold Version.ok at h ⊢
  cases r with
  | add y x =>
    obtain rfl := (Policy.grant_iff.mp p).2.2.2
    exact ⟨h.grant x,trivial⟩
  | remove y x =>
    obtain rfl := (Policy.remove_iff.mp p).2.2.2
    dsimp only [Event.author] at h
    rcases h.remove (names M q) p with ⟨rev,fit⟩ | ⟨_,j,hit,i,hi,atv,fit⟩
    · obtain ⟨_,auth,_⟩ := Policy.revocable_iff.mp rev
      rw [action,address_none.mpr auth.waiting]
      exact ⟨fit,trivial⟩
    · rw [action,hit,Option.elim_some,find_at h hi atv]
      exact ⟨fit,hi⟩
  | update x =>
    have row := Policy.update_row p
    cases a with
    | join x' =>
      obtain rfl : x' = x := Option.some.inj row
      exact ⟨h.join (names M q) p,trivial⟩
    | update x' =>
      obtain rfl : x' = x := Option.some.inj row
      dsimp only [Event.author] at h
      obtain ⟨j,hit,i,hi,atv,fit⟩ := h.update (names M q) p
      rw [action,hit,Option.getD_some,find_at h hi atv]
      exact ⟨fit,hi⟩
    | _ => cases row
  | _ => cases p

def sourceVersion (db : Book Q M) (g : Variants.C1.History (Fin M)) (x : Fin M) :
    Option (Version Q M) :=
  let s := g.inbox x
  let j := g.dag.cut s
  if s = g.dag.atEvent j then some (db j) else none

def publish (db : Book Q M) (q : Fin Q) (g : Variants.C1.History (Fin M))
    (a : Variants.C1.Event (Fin M)) : Version Q M :=
  match sourceVersion db g a.author with
  | some v => edit q g.rank v (action g v a)
  | none => reset q g a

theorem sourced {db : Book Q M} {x : Fin M} {v : Version Q M}
    (h : sourceVersion db g x = some v) :
    ∃ j ∈ g.seen, g.inbox x = g.dag.atEvent j ∧ db j = v := by
  simp only [sourceVersion] at h
  split at h
  · rename_i eq
    let j := g.dag.cut (g.inbox x)
    have m : j ∈ g.inbox x := (congrArg (fun v : View ↦ j ∈ v) eq).mpr
      (Finset.mem_insert_self ..)
    exact ⟨j,g.sub x m,eq,Option.some.inj h⟩
  contradiction

def Catalog (g : Variants.C1.History (Fin M)) (db : Book Q M) : Prop :=
  ∀ j ∈ g.seen, (db j).ok (roster g (g.dag.atEvent j))

variable {db : Book Q M} {v : Version Q M} {x : Fin M}

theorem Catalog.get (cat : Catalog g db) (old : sourceVersion db g x = some v) :
    v.ok (roster g (g.inbox x)) := by
  obtain ⟨j,mem,eq,rfl⟩ := sourced old
  rw [eq]
  exact cat j mem

theorem publish_ok (q : Fin Q) (cat : Catalog g db) (p : Permit g creator r a) :
    (publish db q g a).ok (after g a) := by
  unfold publish
  split
  · exact (edit_ok q p (cat.get (by assumption))).1
  exact reset_ok

theorem Version.size {s : View} (h : v.ok (roster g s)) : v.n ≤ M :=
  h.count ▸ (card_le g s).trans_eq (Fintype.card_fin M)

theorem Version.pos (h : v.ok (after g a)) (p : Permit g creator r a) : 0 < v.n :=
  h.count ▸ Finset.card_pos.mpr (after_nonempty p)

theorem Version.old {s : View} (h : v.ok (roster g s)) {g' : Variants.C1.History (Fin M)}
    (ext : g.Extends g') (sub : s ⊆ g.seen) : v.ok (roster g' s) := by
  rw [roster_stable ext sub]
  exact h

theorem Catalog.retain (cat : Catalog g db) {g' : Variants.C1.History (Fin M)}
    (ext : g.Extends g') {j : ℕ} (hit : j ∈ g.seen) :
    (db j).ok (roster g' (g'.dag.atEvent j)) := by
  rw [ext.atEvent hit]
  exact Version.old (cat _ hit) ext (g.dag.event_subset g.closed hit)

theorem Catalog.receive (cat : Catalog g db) (u : Fin M) (i : ℕ) :
    Catalog (g.receive u i) db :=
  fun _ mem ↦ cat.retain (g.receive_extends u i) mem

theorem Catalog.send (cat : Catalog g db) (p : Permit g creator r a) (q : Fin Q) :
    Catalog (g.publish a) (Function.update db g.rank (publish db q g a)) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | mem
  · rw [Function.update_self]
    exact publish_ok _ cat p
  rw [Function.update_of_ne (g.before mem).ne]
  exact cat.retain (g.publish_extends a) mem

theorem edit_cost {c : Change} {j : ℕ} (q : Fin Q) (h : Legal v.n c) :
    let w := edit q j v c
    w.dirty ⊆ parents w.n ∧ w.dirty.card ≤ 2 * Nat.clog 2 (max v.n w.n) := by
  cases c with
  | keep => simp [edit]
  | grow =>
    dsimp only [edit]
    rw [max_eq_right (Nat.le_succ _)]
    exact ⟨path_parents (by omega), (add_cost v.n).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))⟩
  | replace i =>
    have lt := (leaf_iff.mp h).2
    dsimp only [edit]
    rw [max_self]
    exact ⟨path_parents lt,(depth lt).trans (by omega)⟩
  | shrink i =>
    dsimp only [edit]
    rw [max_eq_left (Nat.sub_le ..)]
    exact ⟨Finset.inter_subset_right, remove_cost (leaf_iff.mp h).2⟩

theorem publish_cost (cat : Catalog g db) (p : Permit g creator r a) (q : Fin Q) :
    let w := publish db q g a
    w.dirty ⊆ parents w.n ∧ w.dirty.card ≤ w.n - 1 ∧
    match sourceVersion db g a.author with
    | some u => w.dirty.card ≤ 2 * Nat.clog 2 (max u.n w.n)
    | none => w.dirty.card = w.n - 1 := by
  dsimp only [publish]
  cases h : sourceVersion db g a.author with
  | none => simp [reset]
  | some u =>
    obtain ⟨sub,cost⟩ := edit_cost (j := g.rank) q (v := u) (edit_ok q p (cat.get h)).2
    exact ⟨sub,(Finset.card_le_card sub).trans_eq (Heap.rebuild _),cost⟩

theorem sequential_update (q : Fin Q)
    (p : Permit g creator (.update x) (.update x)) (cat : Catalog g db)
    (old : sourceVersion db g x = some v) :
    let w := publish db q g (.update x)
    w.n = v.n ∧ ∃ i ∈ leaves w.n, w.dirty = path i ∧
      w.dirty.card = Nat.log 2 i ∧ w.dirty.card ≤ Nat.clog 2 w.n := by
  have h := cat.get old
  have ok := (edit_ok q p h).2
  dsimp only [action,Event.author,Legal] at ok
  dsimp only [publish,Event.author]
  rw [old]
  exact ⟨rfl,_,ok,rfl,Heap.length _,depth (leaf_iff.mp ok).2⟩

theorem single_uses_old (db : Book Q M) (g : Variants.C1.History (Fin M)) (x : Fin M)
    (ne : (g.inbox x).Nonempty) (h : ¬g.dag.Fork (g.inbox x)) :
    ∃ j ∈ g.inbox x, sourceVersion db g x = some (db j) := by
  obtain ⟨j,⟨m,eq⟩,_⟩ := single_of_not_fork g x ne h
  exact ⟨j,m,by simp [sourceVersion,eq,g.dag.cut_event]⟩

end BeeKEMVariants.Dynamic.Stage
