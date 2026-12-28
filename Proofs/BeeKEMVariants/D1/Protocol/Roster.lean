module

public import Proofs.BeeKEMVariants.Common.History
public import Proofs.BeeKEMVariants.D1.Protocol.Cuts
public import Proofs.BeeKEMVariants.Common.Policy
public import Proofs.BeeKEMVariants.D1.Leaves

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Roster

open BeeKEMVariants.Dynamic.Heap

variable {U : Type} [DecidableEq U]
variable {g h : History U} {s : View} {i j : Nat} {a : Event U} {x u y creator : U}

def address (g : History U) (s : View) (x : U) : Option Nat :=
  if Policy.active g.dag g.event s x then latest g.event s x else none

def roster (g : History U) (s : View) : View :=
  s.filter fun i ↦ address g s (g.event i).author = some i

def post (g : History U) (a : Event U) : View :=
  (g.publish a).dag.atEvent g.rank

def after (g : History U) (a : Event U) : View :=
  roster (g.publish a) (post g a)

theorem address_iff :
    address g s x = some i ↔ Active g.dag g.event s x ∧ latest g.event s x = some i := by
  simp [address, Policy.active_iff]

theorem address_exists :
    (∃ i, address g s x = some i) ↔ Active g.dag g.event s x := by
  constructor
  · rintro ⟨i, hi⟩
    exact (address_iff.mp hi).1
  · intro act
    have nm := active_rows act
    exact ⟨_, address_iff.mpr ⟨act, by rw [latest, dite_eq_left nm]⟩⟩

theorem address_none :
    address g s x = none ↔ ¬ Active g.dag g.event s x := by
  rw [← address_exists]
  cases address g s x <;> simp

theorem address_row (hit : address g s x = some i) :
    i ∈ s ∧ (g.event i).row = some x ∧ (g.event i).author = x ∧
      ∀ j ∈ rows g.event s x, j ≤ i := by
  obtain ⟨act, eq⟩ := address_iff.mp hit
  have nm := active_rows act
  rw [latest, dite_eq_left nm, Option.some.injEq] at eq
  subst i
  obtain ⟨m, r⟩ := Finset.mem_filter.mp (Finset.max'_mem _ nm)
  exact ⟨m, r, Event.author_of_row r, fun j hj ↦ Finset.le_max' _ j hj⟩

theorem address_unique (left : address g s x = some i) (right : address g s y = some i) :
    x = y := (address_row left).2.2.1.symm.trans (address_row right).2.2.1

theorem address_source (act : Active g.dag g.event (g.dag.atEvent i) x) :
    address g (g.dag.atEvent i) x = some (source act) := by
  apply address_iff.mpr
  exact ⟨act, by rw [latest, dite_eq_left (active_rows act)]; rfl⟩

theorem mem_roster :
    i ∈ roster g s ↔ ∃ x, address g s x = some i := by
  constructor
  · exact fun h ↦ ⟨_, (Finset.mem_filter.mp h).2⟩
  · rintro ⟨x, hit⟩
    obtain ⟨m, _, au, _⟩ := address_row hit
    exact Finset.mem_filter.mpr ⟨m, by rw [au, hit]⟩

theorem roster_sub (g : History U) (s : View) : roster g s ⊆ s :=
  Finset.filter_subset _ _

def members (g : History U) (s : View) : Finset U :=
  (roster g s).image fun i ↦ (g.event i).author

theorem mem_members :
    x ∈ members g s ↔ Active g.dag g.event s x := by
  rw [members, Finset.mem_image, ← address_exists]
  constructor
  · rintro ⟨i, mem, rfl⟩
    exact ⟨i, (Finset.mem_filter.mp mem).2⟩
  · rintro ⟨i, hit⟩
    exact ⟨i, mem_roster.mpr ⟨x, hit⟩, (address_row hit).2.2.1⟩

theorem card_members (g : History U) (s : View) :
    (members g s).card = (roster g s).card := by
  apply Finset.card_image_iff.mpr
  intro i hi j hj eq
  have first := (Finset.mem_filter.mp hi).2
  change (g.event i).author = (g.event j).author at eq
  rw [eq] at first
  exact Option.some.inj (first.symm.trans (Finset.mem_filter.mp hj).2)

theorem card_le [Fintype U] (g : History U) (s : View) :
    (roster g s).card ≤ Fintype.card U := by
  rw [← card_members]
  exact Finset.card_le_univ _

theorem mem_event :
    j ∈ roster g (g.dag.atEvent i) ↔
      ∃ x, ∃ act : Active g.dag g.event (g.dag.atEvent i) x, source act = j := by
  rw [mem_roster]
  constructor
  · rintro ⟨x, hit⟩
    have act := (address_iff.mp hit).1
    exact ⟨x, act, Option.some.inj ((address_source act).symm.trans hit)⟩
  · rintro ⟨x, act, rfl⟩
    exact ⟨x, address_source act⟩

theorem mem_after :
    i ∈ after g a ↔
      ∃ x, ∃ act : Active (g.publish a).dag (g.publish a).event (post g a) x,
        source act = i :=
  mem_event

theorem roster_stable (ext : History.Extends g h) (sub : s ⊆ g.seen) :
    roster h s = roster g s := by
  have same (x : U) : address h s x = address g s x := by
    have ac : Policy.active h.dag h.event s x = Policy.active g.dag g.event s x := by
      rw [Bool.eq_iff_iff, Policy.active_iff, Policy.active_iff, ext.active sub]
    simp only [address, ac, latest, ext.rows_eq sub]
  ext i
  simp only [mem_roster, same]

theorem frontier (ext : History.Extends g h) (old : i ∈ g.seen)
    (view : h.inbox x = h.dag.atEvent i) :
    roster h (h.inbox x) = roster g (g.dag.atEvent i) := by
  rw [view, ext.atEvent old]
  exact roster_stable ext (g.dag.event_subset g.closed old)

omit [DecidableEq U] in
theorem single_of_not_fork (g : History U) (x : U) (ne : (g.inbox x).Nonempty)
    (single : ¬ g.dag.Fork (g.inbox x)) :
    ∃! i, i ∈ g.inbox x ∧ g.inbox x = g.dag.atEvent i := by
  have ex : ∃ i ∈ g.inbox x, g.inbox x = g.dag.atEvent i := by
    by_contra missing
    exact single ⟨ne, fun i hi eq ↦ missing ⟨i, hi, eq⟩⟩
  obtain ⟨i, hi, eq⟩ := ex
  refine ⟨i, ⟨hi, eq⟩, fun j hj ↦ ?_⟩
  exact (g.dag.cut_event j).symm.trans
    ((congrArg g.dag.cut (hj.2.symm.trans eq)).trans (g.dag.cut_event i))

theorem latest_insert (sub : s ⊆ g.seen) (hc : g.dag.Closed s) (known : i ∈ g.seen)
    (hi : i ∉ s) (x : U) :
    latest g.event (insert i s) x =
      if (g.event i).row = some x then some i else latest g.event s x := by
  by_cases hit : (g.event i).row = some x
  · have mem : i ∈ rows g.event (insert i s) x :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., hit⟩
    have nm : (rows g.event (insert i s) x).Nonempty := ⟨i, mem⟩
    rw [ite_eq_left hit, latest, dite_eq_left nm, Option.some.injEq,
      Finset.max'_eq_iff]
    refine ⟨mem, ?_⟩
    intro j hj
    obtain ⟨m, row⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_insert.mp m with rfl | m
    · exact le_rfl
    exact le_of_not_gt fun lt ↦ hi (hc j m (g.ordered i known j (sub m) lt
      ((Event.author_of_row hit).trans (Event.author_of_row row).symm)))
  · have same : rows g.event (insert i s) x = rows g.event s x := by
      rw [rows, Finset.filter_insert, ite_eq_right hit]; rfl
    simp only [ite_eq_right hit, latest, same]

theorem incoming {xs : List Nat} (t : Boundary.Topo g.dag s xs)
    (sub : s ⊆ g.seen) (hc : g.dag.Closed s) (known : i ∈ g.seen)
    (hi : i ∉ s) (ready : g.dag.past i ⊆ s) :
    address g (insert i s) x = some j ↔
      (if (g.event i).structural then
        (Active g.dag g.event s x ∨ g.event i = .join x) ∧
        Boundary.lastDrop g.event (Boundary.structuralOrder g.event xs) x ≤
          Boundary.pivot (Boundary.stack g.dag g.event s)
            (structuralView g.event (g.dag.past i)).card ∧
        Boundary.target (g.event i) ≠ some x
      else Active g.dag g.event s x) ∧
      (if (g.event i).row = some x then some i else latest g.event s x) = some j := by
  rw [address_iff, Boundary.active_increment t hc hi ready, latest_insert sub hc known hi]

theorem latest_publish (g : History U) (a : Event U) (x : U) :
    latest (g.publish a).event (post g a) x =
      if a.row = some x then some g.rank else latest g.event (g.inbox a.author) x := by
  have ext := g.publish_extends a
  have sub := g.sub a.author
  have known : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
  rw [post, DAG.atEvent, History.publish_past,
    latest_insert (sub.trans ext.seen) (ext.closed sub (g.localClosed _))
      known (fun h ↦ g.fresh (sub h)), History.publish_event]
  simp only [latest, ext.rows_eq sub]

abbrev Permit (g : History U) (creator : U) (r : Security.Request U) (a : Event U) : Prop :=
  Policy.publish g.dag g.event g.seen g.inbox creator r = some a

theorem address_post :
    address (g.publish a) (post g a) x = some i ↔
      ((Active g.dag g.event (g.inbox a.author) x ∨ a = .join x) ∧
        ¬ ∃ y, a = .remove y x) ∧
      (if a.row = some x then some g.rank else latest g.event (g.inbox a.author) x) = some i := by
  rw [address_iff, latest_publish, post, History.publish_active]

theorem address_join (g : History U) (u x : U) :
    address (g.publish (.join u)) (post g (.join u)) x =
      if x = u then some g.rank else address g (g.inbox u) x := by
  apply Option.ext
  intro i
  by_cases eq : x = u
  · subst x
    simp [address_post, Event.author, Event.row]
  · rw [address_post, ite_eq_right eq, address_iff]
    simp [Event.author, Event.row, Ne.symm eq]

theorem address_update (ok : Permit g creator (.update u) (.update u)) (x : U) :
    address (g.publish (.update u)) (post g (.update u)) x =
      if x = u then some g.rank else address g (g.inbox u) x := by
  apply Option.ext
  intro i
  by_cases eq : x = u
  · subst x
    simp [address_post, Event.author, Event.row, Policy.update_iff.mp ok]
  · rw [address_post, ite_eq_right eq, address_iff]
    simp [Event.author, Event.row, Ne.symm eq]

theorem address_remove (g : History U) (y u x : U) :
    address (g.publish (.remove y u)) (post g (.remove y u)) x =
      if x = u then none else address g (g.inbox y) x := by
  apply Option.ext
  intro i
  by_cases eq : x = u
  · subst x
    simp [address_post, Event.author, Event.row]
  · rw [address_post, ite_eq_right eq, address_iff]
    simp [Event.author, Event.row, Ne.symm eq]

theorem address_grant (g : History U) (y u x : U) :
    address (g.publish (.grant y u)) (post g (.grant y u)) x =
      address g (g.inbox y) x := by
  apply Option.ext
  intro i
  rw [address_post, address_iff]
  simp [Event.author, Event.row]

private theorem after_switch {new : Option Nat}
    (change : ∀ x, address (g.publish a) (post g a) x =
      if x = u then new else address g s x) :
    i ∈ after g a ↔ new = some i ∨ i ∈ roster g s ∧ address g s u ≠ some i := by
  rw [after, mem_roster, mem_roster]
  constructor
  · rintro ⟨x, hit⟩
    rw [change] at hit
    split at hit
    · exact .inl hit
    · rename_i ne
      exact .inr ⟨⟨x, hit⟩, fun bad ↦ ne (address_unique hit bad)⟩
  · rintro (hit | ⟨⟨x, hit⟩, ne⟩)
    · exact ⟨u, by rw [change, ite_eq_left rfl, hit]⟩
    · have other : x ≠ u := by rintro rfl; exact ne hit
      exact ⟨x, by rw [change, ite_eq_right other, hit]⟩

theorem after_join (ok : Permit g creator (.update u) (.join u)) :
    after g (.join u) = insert g.rank (roster g (g.inbox u)) := by
  have old := address_none.mpr (Policy.join_iff.mp ok).1
  ext i
  rw [after_switch (address_join g u), old, Finset.mem_insert]
  simp [eq_comm]

theorem after_update (ok : Permit g creator (.update u) (.update u))
    (hit : address g (g.inbox u) u = some j) :
    after g (.update u) = insert g.rank ((roster g (g.inbox u)).erase j) := by
  ext i
  rw [after_switch (address_update ok), hit, Finset.mem_insert, Finset.mem_erase]
  simp [eq_comm, and_comm]

theorem after_remove (hit : address g (g.inbox y) u = some j) :
    after g (.remove y u) = (roster g (g.inbox y)).erase j := by
  ext i
  rw [after_switch (address_remove g y u), hit, Finset.mem_erase]
  simp [eq_comm, and_comm]

theorem after_revoke (rev : Policy.revocable g.dag g.event (g.inbox y) y u = true) :
    after g (.remove y u) = roster g (g.inbox y) := by
  obtain ⟨_, auth, _⟩ := Policy.revocable_iff.mp rev
  ext i
  rw [after_switch (address_remove g y u), address_none.mpr auth.waiting]
  simp

theorem after_grant (g : History U) (y u : U) :
    after g (.grant y u) = roster g (g.inbox y) := by
  ext i
  simp only [after, mem_roster, address_grant]

theorem rank_fresh (g : History U) (y : U) : g.rank ∉ roster g (g.inbox y) :=
  fun mem ↦ g.fresh (g.sub y (roster_sub g _ mem))

theorem two_of_remove (ok : Permit g creator (.remove y u) (.remove y u))
    (hit : address g (g.inbox y) u = some j) : 1 < (roster g (g.inbox y)).card := by
  obtain ⟨active, _, ne, _⟩ := Policy.remove_iff.mp ok
  obtain ⟨i, own⟩ := address_exists.mpr active
  apply Finset.one_lt_card.mpr
  refine ⟨i, mem_roster.mpr ⟨y, own⟩, j, mem_roster.mpr ⟨u, hit⟩, ?_⟩
  rintro rfl
  exact ne (address_unique own hit)

theorem author_active {r : Security.Request U} (ok : Permit g creator r a) :
    Active (g.publish a).dag (g.publish a).event (post g a) a.author := by
  rw [post, History.publish_active]
  cases r with
  | add y u =>
    obtain ⟨act, _, _, rfl⟩ := Policy.grant_iff.mp ok
    simp [Event.author, act]
  | remove y u =>
    obtain ⟨act, _, ne, rfl⟩ := Policy.remove_iff.mp ok
    simp [Event.author, act, Ne.symm ne]
  | update u =>
    have row := Policy.update_row ok
    cases a with
    | join x => simp [Event.author]
    | update x =>
      obtain rfl : x = u := Option.some.inj row
      simp [Event.author, Policy.update_iff.mp ok]
    | _ => cases row
  | _ => cases ok

theorem after_nonempty {r : Security.Request U} (ok : Permit g creator r a) :
    (after g a).Nonempty :=
  ⟨_, mem_after.mpr ⟨a.author, author_active ok, rfl⟩⟩

section Heap

variable {α : Type} {tag : Nat ↪ α} {n v : Nat} {t : Layout α} {e : α}

structure Fits (tag : Nat ↪ α) (s : View) (n : Nat) (t : Layout α) : Prop where
  wired : Wired n t
  count : s.card = n
  atomic : ∀ v ∈ leaves n, ∃ e, t v = .leaf e
  exacts : ∀ e, Present t n e ↔ ∃ i ∈ s, e = tag i

namespace Fits

theorem leaf_dep (ok : Fits tag s n t) (hv : v ∈ leaves n) :
    (t v).dep e ↔ t v = .leaf e := by
  obtain ⟨a, eq⟩ := ok.atomic v hv
  simp [eq, Node.dep, eq_comm]

theorem locate (ok : Fits tag s n t) (hi : i ∈ s) :
    ∃ v ∈ leaves n, t v = .leaf (tag i) := by
  obtain ⟨v, hv, he⟩ := (ok.exacts _).mpr ⟨i, hi, rfl⟩
  exact ⟨v, hv, (ok.leaf_dep hv).mp he⟩

theorem inj (ok : Fits tag s n t) : Set.InjOn t ↑(leaves n) := by
  classical
  have eq : (leaves n).image t = s.image (fun i ↦ Node.leaf (tag i)) := by
    ext a
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨e, he⟩ := ok.atomic v hv
      obtain ⟨i, hi, rfl⟩ := (ok.exacts e).mp ⟨v, hv, (ok.leaf_dep hv).mpr he⟩
      exact ⟨i, hi, he.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ok.locate hi
  have injective : Function.Injective (fun i ↦ Node.leaf (tag i)) :=
    fun _ _ h ↦ tag.injective (Node.leaf.inj h)
  apply Finset.card_image_iff.mp
  rw [eq, Finset.card_image_of_injective _ injective, ok.count, leaves, Nat.card_Ico]
  omega

theorem outside (ok : Fits tag s n t) (hv : v ∈ leaves n) (atv : t v = .leaf (tag i)) :
    Outside t n v e ↔ ∃ j ∈ s.erase i, e = tag j := by
  constructor
  · rintro ⟨k, hk, ne, dep⟩
    obtain ⟨j, hj, rfl⟩ := (ok.exacts e).mp ⟨k, hk, dep⟩
    refine ⟨j, Finset.mem_erase.mpr ⟨?_, hj⟩, rfl⟩
    rintro rfl
    exact ne (ok.inj hk hv (((ok.leaf_dep hk).mp dep).trans atv.symm))
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨k, hk, atK⟩ := ok.locate mem
    refine ⟨k, hk, ?_, (ok.leaf_dep hk).mpr atK⟩
    rintro rfl
    exact ne (tag.injective (Node.leaf.inj (atK.symm.trans atv)))

private theorem tagged_insert :
    (∃ j ∈ insert i s, e = tag j) ↔ e = tag i ∨ ∃ j ∈ s, e = tag j := by
  simp

theorem empty (tag : Nat ↪ α) (t : Layout α) : Fits tag ∅ 0 t := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp [Wired, parents]
  · simp
  · simp [Present]

theorem mem_of_leaf (ok : Fits tag s n t) (hv : v ∈ leaves n)
    (atv : t v = .leaf (tag i)) : i ∈ s := by
  obtain ⟨k, hk, eq⟩ := (ok.exacts _).mp ⟨v, hv, (ok.leaf_dep hv).mpr atv⟩
  exact (tag.injective eq).symm ▸ hk

theorem editRotate (ok : Fits tag s n t) (nm : Nat → α) (fresh : j ∉ s)
    (hv : v ∈ leaves n) (atv : t v = .leaf (tag i)) :
    Fits tag (insert j (s.erase i)) n (rotate t n v (tag j) nm) := by
  have mem := ok.mem_of_leaf hv atv
  refine ⟨ok.wired.rotate nm (tag j) hv, ?_, ?_, ?_⟩
  · have pos := Finset.card_pos.mpr (show s.Nonempty from ⟨i, mem⟩)
    rw [Finset.card_insert_of_notMem (fun h ↦ fresh (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem mem, ← ok.count]
    omega
  · intro k hk
    rw [rotate_leaf nm (tag j) hk]
    split
    · exact ⟨_, rfl⟩
    · exact ok.atomic k hk
  · intro e
    rw [rotate_present nm (tag j) hv, ok.outside hv atv, tagged_insert]

theorem editGrow (ok : Fits tag s n t) (nm : Nat → α) (fresh : j ∉ s) :
    Fits tag (insert j s) (n+1) (grow t n (tag j) nm) := by
  refine ⟨ok.wired.grow nm (tag j), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem fresh, ok.count]
  · intro k hk
    rw [grow_leaf nm (tag j) hk]
    rw [leaf_iff] at hk
    split
    · exact ⟨_, rfl⟩
    split
    · exact ok.atomic n (leaf_iff.mpr (by omega))
    · exact ok.atomic k (leaf_iff.mpr (by omega))
  · intro e
    rw [grow_present nm (tag j), ok.exacts, tagged_insert]

theorem editShrink (ok : Fits tag s n t) (nm : Nat → α)
    (hv : v ∈ leaves n) (atv : t v = .leaf (tag i)) :
    Fits tag (s.erase i) (n-1) (shrink t n v nm) := by
  have mem := ok.mem_of_leaf hv atv
  refine ⟨ok.wired.shrink nm hv, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem mem, ok.count]
  · intro k hk
    rw [shrink_leaf nm hk]
    exact ok.atomic _ (beforeShrink_ok hv hk).1
  · intro e
    rw [shrink_present nm hv, ok.outside hv atv]

theorem reuse (old : Fits tag (roster g (g.dag.atEvent i)) n t)
    (ext : History.Extends g h) (known : i ∈ g.seen)
    (view : h.inbox x = h.dag.atEvent i) : Fits tag (roster h (h.inbox x)) n t := by
  rw [frontier ext known view]
  exact old

theorem join (old : Fits tag (roster g (g.inbox u)) n t) (nm : Nat → α)
    (ok : Permit g creator (.update u) (.join u)) :
    Fits tag (after g (.join u)) (n+1) (grow t n (tag g.rank) nm) := by
  rw [after_join ok]
  exact old.editGrow nm (rank_fresh g u)

theorem first (creator : U) (tag : Nat ↪ α) (t : Layout α) (nm : Nat → α) :
    Fits tag (after (History.empty creator) (.join creator)) 1 (grow t 0 (tag 1) nm) := by
  have ok : Permit (History.empty creator) creator (.update creator) (.join creator) := by
    apply Policy.join_iff.mpr
    refine ⟨?_, .inl ⟨rfl, rfl⟩⟩
    intro act
    obtain ⟨i, hi⟩ := active_rows act
    exact Finset.notMem_empty i (Finset.mem_filter.mp hi).1
  have old : Fits tag (roster (History.empty creator) ((History.empty creator).inbox creator))
      0 t := by
    have blank : roster (History.empty creator) ((History.empty creator).inbox creator) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi ↦ Finset.notMem_empty i (roster_sub _ _ hi)
    rw [blank]
    exact empty tag t
  exact old.join nm ok

theorem update (old : Fits tag (roster g (g.inbox u)) n t) (nm : Nat → α)
    (ok : Permit g creator (.update u) (.update u)) :
    ∃ j, address g (g.inbox u) u = some j ∧ ∃ v ∈ leaves n, t v = .leaf (tag j) ∧
      Fits tag (after g (.update u)) n (rotate t n v (tag g.rank) nm) := by
  obtain ⟨j, hit⟩ := address_exists.mpr (Policy.update_iff.mp ok)
  obtain ⟨v, hv, atv⟩ := old.locate (mem_roster.mpr ⟨u, hit⟩)
  refine ⟨j, hit, v, hv, atv, ?_⟩
  rw [after_update ok hit]
  exact old.editRotate nm (rank_fresh g u) hv atv

theorem remove (old : Fits tag (roster g (g.inbox y)) n t) (nm : Nat → α)
    (ok : Permit g creator (.remove y u) (.remove y u)) :
    (Policy.revocable g.dag g.event (g.inbox y) y u = true ∧
      Fits tag (after g (.remove y u)) n t) ∨
    (1 < n ∧ ∃ j, address g (g.inbox y) u = some j ∧
      ∃ v ∈ leaves n, t v = .leaf (tag j) ∧
        Fits tag (after g (.remove y u)) (n-1) (shrink t n v nm)) := by
  rcases (Policy.remove_iff.mp ok).2.1 with active | rev
  · obtain ⟨j, hit⟩ := address_exists.mpr active
    obtain ⟨v, hv, atv⟩ := old.locate (mem_roster.mpr ⟨u, hit⟩)
    refine .inr ⟨old.count ▸ two_of_remove ok hit, j, hit, v, hv, atv, ?_⟩
    rw [after_remove hit]
    exact old.editShrink nm hv atv
  · exact .inl ⟨rev, by rw [after_revoke rev]; exact old⟩

theorem grant (old : Fits tag (roster g (g.inbox y)) n t) (u : U) :
    Fits tag (after g (.grant y u)) n t := by
  rw [after_grant]
  exact old

theorem root_event (fit : Fits tag (roster g (g.dag.atEvent i)) n t)
    (pos : 0 < n) (e : α) :
    (t 1).dep e ↔ ∃ x, ∃ act : Active g.dag g.event (g.dag.atEvent i) x,
      e = tag (source act) := by
  rw [fit.wired.dep_iff pos]
  change Present t n e ↔ _
  rw [fit.exacts]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨x, act, rfl⟩ := mem_event.mp hi
    exact ⟨x, act, rfl⟩
  · rintro ⟨x, act, rfl⟩
    exact ⟨_, mem_event.mpr ⟨x, act, rfl⟩, rfl⟩

theorem root_source {r : Security.Request U} (fit : Fits tag (after g a) n t)
    (ok : Permit g creator r a) (e : α) :
    (t 1).dep e ↔ ∃ x, ∃ act : Active (g.publish a).dag (g.publish a).event (post g a) x,
      e = tag (source act) :=
  root_event (g := g.publish a) (i := g.rank) fit
    (fit.count ▸ Finset.card_pos.mpr (after_nonempty ok)) e

end Fits

def base (tag : Nat ↪ α) (xs : List Nat) : Layout α :=
  fun v ↦ .leaf (tag ((xs[v - xs.length]?).getD 0))

def rebuild (tag : Nat ↪ α) (nm : Nat → α) (xs : List Nat) : Layout α :=
  build xs.length (base tag xs) (parents xs.length) nm

theorem rebuild_leaf (tag : Nat ↪ α) (nm : Nat → α) {xs : List Nat}
    (hv : v ∈ leaves xs.length) :
    rebuild tag nm xs v =
      .leaf (tag (xs[v - xs.length]'(by rw [leaf_iff] at hv; omega))) := by
  rw [leaf_iff] at hv
  unfold rebuild
  rw [build_leaf nm hv.1, base, List.getElem?_eq_getElem (by omega)]
  rfl

theorem Fits.rebuild_list (tag : Nat ↪ α) (nm : Nat → α) {xs : List Nat}
    (nd : xs.Nodup) (listed : xs.toFinset = s) :
    Fits tag s xs.length (rebuild tag nm xs) := by
  refine ⟨full_rebuild nm _ _, ?_, ?_, ?_⟩
  · rw [← listed, List.toFinset_card_of_nodup nd]
  · intro v hv
    exact ⟨_, rebuild_leaf tag nm hv⟩
  · intro e
    constructor
    · rintro ⟨v, hv, dep⟩
      rw [rebuild_leaf tag nm hv, Node.dep] at dep
      exact ⟨_, by rw [← listed, List.mem_toFinset]; exact List.getElem_mem _, dep⟩
    · rintro ⟨i, hi, rfl⟩
      rw [← listed, List.mem_toFinset, List.mem_iff_getElem] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      have hv : xs.length+k ∈ leaves xs.length := leaf_iff.mpr (by omega)
      refine ⟨_, hv, ?_⟩
      rw [rebuild_leaf tag nm hv, Node.dep]
      simp

theorem Fits.rebuild_members (tag : Nat ↪ α) (nm : Nat → α) {users : List U}
    (nd : users.Nodup) (members : ∀ x, x ∈ users ↔ Active g.dag g.event s x)
    (last : U → Nat) (correct : ∀ x ∈ users, latest g.event s x = some (last x)) :
    Fits tag (roster g s) users.length (rebuild tag nm (users.map last)) := by
  have hit (x : U) (hx : x ∈ users) : address g s x = some (last x) :=
    address_iff.mpr ⟨(members x).mp hx, correct x hx⟩
  have unique : (users.map last).Nodup := nd.map_on fun x hx y hy eq ↦
    address_unique (hit x hx) (by rw [eq]; exact hit y hy)
  have listed : (users.map last).toFinset = roster g s := by
    ext i
    rw [List.mem_toFinset, List.mem_map, mem_roster]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hit x hx⟩
    · rintro ⟨x, atx⟩
      have hx := (members x).mpr (address_iff.mp atx).1
      exact ⟨x, hx, Option.some.inj ((hit x hx).symm.trans atx)⟩
  simpa only [List.length_map] using Fits.rebuild_list tag nm unique listed

theorem Fits.rebuild_after (g : History U) (a : Event U) (tag : Nat ↪ α) (nm : Nat → α) :
    Fits tag (after g a) (after g a).card
      (rebuild tag nm ((after g a).sort (· ≤ ·))) := by
  simpa only [Finset.length_sort] using Fits.rebuild_list tag nm
    ((after g a).sort_nodup (· ≤ ·)) ((after g a).sort_toFinset (· ≤ ·))

end Heap

end Proofs.BeeKEM.Variants.C1.Roster
