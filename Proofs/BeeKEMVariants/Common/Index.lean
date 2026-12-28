module

public import Proofs.BeeKEMVariants.Common.History

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1
namespace History

variable {U : Type} [DecidableEq U]

def base (creator u : U) : Nat := if u = creator then 1 else 0

def authoredOf (v : Nat → Event U) (s : View) (u : U) : View :=
  s.filter fun i ↦ (v i).author = u

def sentOf (v : Nat → Event U) (s : View) (u : U) : List Nat :=
  ((authoredOf v s u).sort (· ≥ ·)).reverse

def countOf (v : Nat → Event U) (s : View) (creator u : U) : Nat :=
  base creator u + (sentOf v s u).length

def indexOf (v : Nat → Event U) (s : View) (creator u : U) (c : Nat) : Option Nat :=
  if base creator u < c then (sentOf v s u)[c - base creator u - 1]? else none

def authored (g : History U) (u : U) : View := authoredOf g.event g.seen u

def sent (g : History U) (u : U) : List Nat := sentOf g.event g.seen u

def count (g : History U) (creator u : U) : Nat := countOf g.event g.seen creator u

def index (g : History U) (creator u : U) (c : Nat) : Option Nat :=
  indexOf g.event g.seen creator u c

variable {g h : History U} {creator u v : U} {c d i j : Nat}

theorem count_eq (g : History U) (creator u : U) :
    g.count creator u = base creator u + (g.sent u).length := rfl

theorem index_eq (g : History U) (creator u : U) (c : Nat) :
    g.index creator u c =
      if base creator u < c then (g.sent u)[c - base creator u - 1]? else none := rfl

@[simp] theorem mem_authored (g : History U) (u : U) (i : Nat) :
    i ∈ g.authored u ↔ i ∈ g.seen ∧ (g.event i).author = u := by
  simp [authored, authoredOf]

@[simp] theorem mem_sent (g : History U) (u : U) (i : Nat) :
    i ∈ g.sent u ↔ i ∈ g.seen ∧ (g.event i).author = u := by
  simp [sent, sentOf, authoredOf]

theorem sorted_sent (g : History U) (u : U) : (g.sent u).SortedLT :=
  List.sortedLT_reverse.mpr (g.authored u).sortedGT_sort

theorem length_sent (g : History U) (u : U) : (g.sent u).length = (g.authored u).card := by
  simp [sent, sentOf, authored]

theorem count_le (g : History U) (creator u : U) :
    g.count creator u ≤ g.seen.card + 1 := by
  have hs : g.authored u ⊆ g.seen := Finset.filter_subset _ _
  have le := Finset.card_le_card hs
  rw [count_eq, length_sent, base]
  split <;> omega

theorem index_iff :
    g.index creator u c = some i ↔
      base creator u < c ∧ (g.sent u)[c - base creator u - 1]? = some i := by
  simp [index_eq]

theorem index_sound (hit : g.index creator u c = some i) :
    i ∈ g.seen ∧ (g.event i).author = u :=
  (g.mem_sent u i).mp (List.mem_of_getElem? (index_iff.mp hit).2)

theorem index_positive (hit : g.index creator u c = some i) : 0 < i :=
  g.positive i (index_sound hit).1

@[simp] theorem index_ne_zero (g : History U) (creator u : U) (c : Nat) :
    g.index creator u c ≠ some 0 := fun hit ↦ (lt_irrefl 0) (index_positive hit)

@[simp] theorem index_zero (g : History U) (creator u : U) : g.index creator u 0 = none := by
  simp [index_eq]

@[simp] theorem index_create (g : History U) (creator : U) :
    g.index creator creator 1 = none := by
  simp [index_eq, base]

theorem index_bounds (hit : g.index creator u c = some i) :
    base creator u < c ∧ c ≤ g.count creator u := by
  obtain ⟨lo, atPos⟩ := index_iff.mp hit
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atPos
  rw [count_eq]
  omega

theorem index_unique (hit : g.index creator u c = some i)
    (also : g.index creator v d = some i) : (u, c) = (v, d) := by
  obtain rfl : u = v := (index_sound hit).2.symm.trans (index_sound also).2
  obtain ⟨hc, x⟩ := index_iff.mp hit
  obtain ⟨hd, y⟩ := index_iff.mp also
  obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.mp y
  have eq := (g.sorted_sent u).nodup.getElem_inj_iff.mp (a.trans b.symm)
  exact congrArg (Prod.mk u) (by omega)

theorem index_complete (creator : U) (hi : i ∈ g.seen) :
    ∃ c, g.index creator (g.event i).author c = some i := by
  let a := (g.event i).author
  have mem : i ∈ g.sent a := (g.mem_sent _ i).mpr ⟨hi, rfl⟩
  obtain ⟨pos, atPos⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨base creator a + pos + 1, index_iff.mpr ⟨by dsimp [a]; omega, ?_⟩⟩
  change (g.sent a)[base creator a + pos + 1 - base creator a - 1]? = _
  rwa [show base creator a + pos + 1 - base creator a - 1 = pos by omega]

theorem count_complete (lo : base creator u < c) (le : c ≤ g.count creator u) :
    ∃ i, g.index creator u c = some i := by
  rw [count_eq] at le
  have hpos : c - base creator u - 1 < (g.sent u).length := by omega
  exact ⟨_, index_iff.mpr ⟨lo, List.getElem?_eq_getElem hpos⟩⟩

@[simp] theorem count_empty (creator u : U) : (empty creator).count creator u = base creator u := by
  simp [count_eq, length_sent, authored, authoredOf, empty]

@[simp] theorem index_empty (creator u : U) (c : Nat) :
    (empty creator).index creator u c = none := by
  simp [index_eq, sent, sentOf, authoredOf, empty]

namespace Extends

theorem authored_mono (a : Extends g h) (u : U) : g.authored u ⊆ h.authored u := by
  intro i hi
  obtain ⟨old, author⟩ := (g.mem_authored u i).mp hi
  exact (h.mem_authored u i).mpr ⟨a.seen old, (congrArg Event.author (a.event i old)).trans author⟩

theorem earlier (a : Extends g h) (hi : i ∈ g.authored u) (hj : j ∈ h.authored u)
    (new : j ∉ g.authored u) : i < j := by
  obtain ⟨mi, ai⟩ := (g.mem_authored u i).mp hi
  obtain ⟨mj, aj⟩ := (h.mem_authored u j).mp hj
  by_contra! le
  have old : j ∈ g.seen := by
    rcases le.eq_or_lt with he | lt
    · exact he.symm ▸ mi
    have same : (h.event j).author = (h.event i).author := by rw [a.event i mi, ai, aj]
    have past := h.ordered j mj i (a.seen mi) lt same
    rw [a.past i mi] at past
    exact g.closed i mi past
  rw [a.event j old] at aj
  exact new ((g.mem_authored u j).mpr ⟨old, aj⟩)

theorem sent_prefix (a : Extends g h) (u : U) : List.IsPrefix (g.sent u) (h.sent u) := by
  let tail := (h.authored u \ g.authored u).sort
  have sorted : (g.sent u ++ tail).SortedLT := by
    refine List.sortedLT_append.mpr ⟨g.sorted_sent _, Finset.sortedLT_sort _, ?_⟩
    intro i hi j hj
    obtain ⟨m, n⟩ := Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hj)
    exact a.earlier ((g.mem_authored _ _).mpr ((g.mem_sent _ _).mp hi)) m n
  refine ⟨tail, sorted.eq_of_mem_iff (h.sorted_sent u) ?_⟩
  intro i
  have mem (l : History U) : i ∈ l.sent u ↔ i ∈ l.authored u :=
    (l.mem_sent _ _).trans (l.mem_authored _ _).symm
  rw [List.mem_append, mem, mem]
  change _ ∨ i ∈ (h.authored u \ g.authored u).sort ↔ _
  rw [Finset.mem_sort, Finset.mem_sdiff]
  exact ⟨fun h₀ ↦ h₀.elim (fun f ↦ a.authored_mono u f) And.left,
    fun f ↦ or_iff_not_imp_left.mpr (fun n ↦ ⟨f, n⟩)⟩

theorem count_mono (a : Extends g h) (creator u : U) :
    g.count creator u ≤ h.count creator u :=
  Nat.add_le_add_left (a.sent_prefix u).length_le _

theorem index_of_le (a : Extends g h) (le : c ≤ g.count creator u) :
    h.index creator u c = g.index creator u c := by
  rw [index_eq, index_eq]
  split
  · rename_i lo
    rw [count_eq] at le
    have lt : c - base creator u - 1 < (g.sent u).length := by omega
    have pre := a.sent_prefix u
    rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (lt.trans_le pre.length_le),
      pre.getElem lt]
  · rfl

theorem index_stable (a : Extends g h) (hit : g.index creator u c = some i) :
    h.index creator u c = some i :=
  (a.index_of_le (index_bounds hit).2).trans hit

theorem index_old (a : Extends g h) (old : i ∈ g.seen) :
    h.index creator u c = some i ↔ g.index creator u c = some i := by
  refine ⟨fun hit ↦ ?_, a.index_stable⟩
  obtain ⟨d, early⟩ := index_complete creator old
  have eq := index_unique hit (a.index_stable early)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact early

theorem index_unique (a : Extends g h) (early : g.index creator u c = some i)
    (late : h.index creator v d = some i) : (u, c) = (v, d) :=
  History.index_unique (a.index_stable early) late

end Extends

section Publish

variable (g : History U) (creator : U) (a : Event U)

theorem authored_publish (u : U) :
    (g.publish a).authored u =
      if u = a.author then insert g.rank (g.authored u) else g.authored u := by
  ext i
  rw [mem_authored, publish_seen, Finset.mem_insert]
  by_cases eq : i = g.rank
  · subst i
    by_cases same : u = a.author <;> simp [same, Ne.symm, g.fresh]
  · by_cases old : i ∈ g.seen
    · rw [(g.publish_extends a).event _ old]
      split <;> simp [eq, old]
    · split <;> simp [eq, old]

theorem count_publish (u : U) :
    (g.publish a).count creator u =
      if u = a.author then g.count creator u + 1 else g.count creator u := by
  have fresh : g.rank ∉ g.authored u := fun hit ↦ g.fresh ((g.mem_authored _ _).mp hit).1
  rw [count_eq, count_eq, length_sent, length_sent, authored_publish]
  split
  · rw [Finset.card_insert_of_notMem fresh, Nat.add_assoc]
  · rfl

@[simp] theorem count_publish_author :
    (g.publish a).count creator a.author = g.count creator a.author + 1 := by
  rw [count_publish, ite_eq_left rfl]

theorem index_publish_stable (hit : g.index creator u c = some i) :
    (g.publish a).index creator u c = some i :=
  (g.publish_extends a).index_stable hit

theorem index_publish_new :
    (g.publish a).index creator a.author (g.count creator a.author + 1) = some g.rank := by
  have lo : base creator a.author < g.count creator a.author + 1 := by
    rw [count_eq]
    omega
  obtain ⟨i, hit⟩ := count_complete lo (g.count_publish_author creator a).ge
  have issued := (index_sound hit).1
  rw [publish_seen] at issued
  rcases Finset.mem_insert.mp issued with rfl | old
  · exact hit
  · have bad := (index_bounds (((g.publish_extends a).index_old old).mp hit)).2
    exact (Nat.not_succ_le_self _ bad).elim

theorem index_publish_new_iff (u : U) (c : Nat) :
    (g.publish a).index creator u c = some g.rank ↔
      (u, c) = (a.author, g.count creator a.author + 1) := by
  refine ⟨fun hit ↦ index_unique hit (g.index_publish_new creator a), fun eq ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact g.index_publish_new creator a

theorem index_publish (u : U) (c : Nat) :
    (g.publish a).index creator u c =
      if (u, c) = (a.author, g.count creator a.author + 1) then some g.rank
      else g.index creator u c := by
  split
  · exact (g.index_publish_new_iff creator a u c).mpr ‹_›
  · rename_i other
    cases early : g.index creator u c with
    | some i => exact g.index_publish_stable creator a early
    | none =>
      cases late : (g.publish a).index creator u c with
      | none => rfl
      | some i =>
        have issued := (index_sound late).1
        rw [publish_seen] at issued
        rcases Finset.mem_insert.mp issued with rfl | old
        · exact (other ((g.index_publish_new_iff creator a u c).mp late)).elim
        · rw [((g.publish_extends a).index_old old).mp late] at early
          contradiction

@[simp] theorem count_receive (x : U) (i : Nat) (u : U) :
    (g.receive x i).count creator u = g.count creator u := rfl

@[simp] theorem index_receive (x : U) (i : Nat) (u : U) (c : Nat) :
    (g.receive x i).index creator u c = g.index creator u c := rfl

end Publish

def readIndex (g : History U) (creator u : U) (c : Nat) (used : View) : Option Nat :=
  (g.index creator u c).filter fun i ↦ (g.event i).row.isSome && decide (i ∉ used)

def markRead (g : History U) (creator u : U) (c : Nat) (used : View) : View :=
  (g.readIndex creator u c used).elim used fun i ↦ insert i used

variable {used used' : View}

theorem readIndex_iff :
    g.readIndex creator u c used = some i ↔
      g.index creator u c = some i ∧ (g.event i = .join u ∨ g.event i = .update u) ∧
        i ∉ used := by
  unfold readIndex
  cases hit : g.index creator u c with
  | none => simp
  | some j =>
    by_cases eq : j = i
    · subst j
      have au := (index_sound hit).2
      cases ev : g.event i <;> simp [ev, Event.author, Event.row] at au ⊢ <;> simp [au]
    · simp [Option.filter, eq]

theorem index_next_none (g : History U) (creator u : U) :
    g.index creator u (g.count creator u + 1) = none := by
  cases hit : g.index creator u (g.count creator u + 1) with
  | none => rfl
  | some i => exact (Nat.not_succ_le_self _ (index_bounds hit).2).elim

theorem readIndex_publish_new (g : History U) (creator : U) (a : Event U)
    (sub : used ⊆ g.seen) :
    (g.publish a).readIndex creator a.author (g.count creator a.author + 1) used =
      if a.row.isSome then some g.rank else none := by
  have fresh : g.rank ∉ used := fun mem ↦ g.fresh (sub mem)
  simp [readIndex, index_publish_new, fresh, Option.filter]

theorem markRead_mono (g : History U) (creator u : U) (c : Nat) (used : View) :
    used ⊆ g.markRead creator u c used := by
  unfold markRead
  cases g.readIndex creator u c used with
  | none => exact Finset.Subset.refl _
  | some => exact Finset.subset_insert _ _

theorem markRead_hit (hit : g.readIndex creator u c used = some i) :
    g.markRead creator u c used = insert i used := by
  rw [markRead, hit]
  rfl

theorem markRead_miss (miss : g.readIndex creator u c used = none) :
    g.markRead creator u c used = used := by
  rw [markRead, miss]
  rfl

theorem markRead_sub (sub : used ⊆ g.seen) :
    g.markRead creator u c used ⊆ g.seen := by
  cases hit : g.readIndex creator u c used with
  | none => rwa [markRead_miss hit]
  | some i =>
    rw [markRead_hit hit]
    exact Finset.insert_subset (index_sound (readIndex_iff.mp hit).1).1 sub

theorem Extends.read_once (a : Extends g h) (hit : g.readIndex creator u c used = some i)
    (kept : g.markRead creator u c used ⊆ used') :
    h.index creator u c = some i ∧ h.readIndex creator u c used' = none := by
  have late := a.index_stable (readIndex_iff.mp hit).1
  rw [markRead_hit hit] at kept
  have mem := kept (Finset.mem_insert_self i used)
  refine ⟨late, ?_⟩
  simp [readIndex, late, mem]

theorem Extends.read_distinct (a : Extends g h) (hit : g.readIndex creator u c used = some i)
    (kept : g.markRead creator u c used ⊆ used')
    (later : h.readIndex creator v d used' = some j) : i ≠ j := by
  intro eq
  subst j
  have old := (readIndex_iff.mp hit).1
  have same := a.index_unique old (readIndex_iff.mp later).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  rw [(a.read_once hit kept).2] at later
  contradiction

end History
end Proofs.BeeKEM.Variants.C1
