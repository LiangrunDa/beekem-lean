module

public import Proofs.BeeKEM.Security.LiveGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Group

variable {U : Type} [DecidableEq U] {P : Suite}
variable (g : Group U P) (u : U)

def authored : View :=
  g.whole.seen.filter fun i ↦ (g.whole.ops i).author = u

def sent : List Nat := ((g.authored u).sort (· ≥ ·)).reverse

def base : Nat := if u = g.whole.net.creator then 1 else 0

def count : Nat := g.base u + (g.sent u).length

def index (c : Nat) : Option Nat :=
  if g.base u < c then (g.sent u)[c - g.base u - 1]? else none

@[simp] theorem mem_sent (i : Nat) :
    i ∈ g.sent u ↔ i ∈ g.whole.seen ∧ (g.whole.ops i).author = u := by
  simp [sent, authored]

theorem nodup : (g.sent u).Nodup :=
  List.nodup_reverse.mpr (Finset.sort_nodup _ _)

variable {g u} {c d e : Nat} {v : U}

theorem index_iff :
    g.index u c = some e ↔ g.base u < c ∧ (g.sent u)[c - g.base u - 1]? = some e := by
  simp [index]

theorem index_sound (h : g.index u c = some e) :
    e ∈ g.whole.seen ∧ (g.whole.ops e).author = u :=
  (g.mem_sent u e).mp (List.mem_of_getElem? (index_iff.mp h).2)

theorem index_unique (h : g.index u c = some e) (h' : g.index v d = some e) :
    (u, c) = (v, d) := by
  obtain rfl : u = v := (index_sound h).2.symm.trans (index_sound h').2
  obtain ⟨hc, h₁⟩ := index_iff.mp h
  obtain ⟨hd, h₂⟩ := index_iff.mp h'
  obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨_, b⟩ := List.getElem?_eq_some_iff.mp h₂
  have := (g.nodup u).getElem_inj_iff.mp (a.trans b.symm)
  exact congrArg (Prod.mk u) (by omega)

theorem index_bounds (h : g.index u c = some e) : g.base u < c ∧ c ≤ g.count u := by
  obtain ⟨hc, he⟩ := index_iff.mp h
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp he
  unfold count
  omega

theorem index_complete (he : e ∈ g.whole.seen) :
    ∃ c, g.index (g.whole.ops e).author c = some e := by
  let x := (g.whole.ops e).author
  have mem : e ∈ g.sent x := (g.mem_sent x e).mpr ⟨he, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨g.base x + i + 1, index_iff.mpr ⟨by dsimp [x]; omega, ?_⟩⟩
  change (g.sent x)[g.base x + i + 1 - g.base x - 1]? = _
  rwa [show g.base x + i + 1 - g.base x - 1 = i by omega]

theorem count_complete (hc : g.base u < c) (le : c ≤ g.count u) :
    ∃ e, g.index u c = some e := by
  unfold count at le
  have h : c - g.base u - 1 < (g.sent u).length := by omega
  exact ⟨_, index_iff.mpr ⟨hc, List.getElem?_eq_getElem h⟩⟩

variable (g u) (a : Action U P) (legal : a.Enabled (g.tree a.author))

theorem authored_publish :
    (g.publish a legal).authored u =
      if u = a.author then insert g.rank (g.authored u) else g.authored u := by
  ext i
  change i ∈ ((insert g.rank g.whole.seen).filter fun i ↦ (g.actions a i).author = u) ↔ _
  by_cases he : i = g.rank
  · subst i
    by_cases same : u = a.author
    · simp [same]
    · simp [same, Ne.symm same, authored, g.fresh]
  by_cases hi : i ∈ g.whole.seen
  · split <;> simp [authored, hi, he, g.actions_old a hi]
  · split <;> simp [authored, hi, he]

theorem sent_publish :
    (g.publish a legal).sent u =
      if u = a.author then g.sent u ++ [g.rank] else g.sent u := by
  rw [sent, g.authored_publish]
  split
  · have lt : ∀ b ∈ g.authored u, g.rank ≥ b :=
      fun _ hb ↦ (g.before (Finset.mem_filter.mp hb).1).le
    have fresh : g.rank ∉ g.authored u :=
      fun h ↦ g.fresh (Finset.mem_filter.mp h).1
    rw [Finset.sort_insert _ lt fresh, List.reverse_cons]
    rfl
  · rfl

@[simp] theorem base_publish : (g.publish a legal).base u = g.base u := rfl

theorem count_publish :
    (g.publish a legal).count u = if u = a.author then g.count u + 1 else g.count u := by
  simp only [count, base_publish, sent_publish]
  split <;> simp [Nat.add_assoc]

theorem index_publish_stable (h : g.index u c = some e) :
    (g.publish a legal).index u c = some e := by
  obtain ⟨hc,he⟩ := index_iff.mp h
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp he
  apply index_iff.mpr
  rw [base_publish, sent_publish]
  refine ⟨hc, ?_⟩
  split
  · rw [List.getElem?_append_left lt, he]
  · exact he

theorem index_publish_new :
    (g.publish a legal).index a.author (g.count a.author + 1) = some g.rank := by
  apply index_iff.mpr
  rw [base_publish, sent_publish, ite_eq_left rfl]
  unfold count
  have es : g.base a.author + (g.sent a.author).length + 1 - g.base a.author - 1 =
      (g.sent a.author).length := by omega
  rw [es, List.getElem?_append_right le_rfl]
  exact ⟨by omega, by simp⟩

theorem index_receive (x : U) (i : Nat) (hi : i ∈ g.whole.seen) (j : Nat) :
    (g.receive x i hi).index u j = g.index u j := rfl

end Proofs.BeeKEM.Security.Live.Group
