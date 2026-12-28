module

public import Proofs.BeeKEMVariants.D1.Transport.Name

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName

open Security

variable {U : Type} {g h : History U} {s t : View} {creator x : U} {i j n : ℕ}

def restrict (g : History U) (s : View) (sub : s ⊆ g.seen) (hc : g.dag.Closed s) :
    History U where
  seen := s
  dag := g.dag
  event := g.event
  inbox y := g.inbox y ∩ s
  closed := hc
  sub _ := Finset.inter_subset_right
  localClosed y k hk :=
    Finset.subset_inter (g.localClosed y k (Finset.mem_inter.mp hk).1)
      (hc k (Finset.mem_inter.mp hk).2)
  positive k hk := g.positive k (sub hk)
  mine k hk := Finset.mem_inter.mpr ⟨g.mine k (sub hk), hk⟩
  ordered k hk m hm := g.ordered k (sub hk) m (sub hm)

theorem restrict_extends (hs : s ⊆ g.seen) (cs : g.dag.Closed s) :
    (restrict g s hs cs).Extends g :=
  ⟨hs, fun _ ↦ Finset.inter_subset_left, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem restrict_mono (hs : s ⊆ g.seen) (cs : g.dag.Closed s)
    (ht : t ⊆ g.seen) (ct : g.dag.Closed t) (st : s ⊆ t) :
    (restrict g s hs cs).Extends (restrict g t ht ct) :=
  ⟨st, fun _ ↦ Finset.inter_subset_inter (Finset.Subset.refl _) st,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable [DecidableEq U]

theorem count_local (g : History U) (creator x : U) :
    History.countOf g.event (g.inbox x) creator x = g.count creator x := by
  have eq : History.authoredOf g.event (g.inbox x) x = g.authored x := by
    ext j
    rw [History.authoredOf, Finset.mem_filter, History.mem_authored]
    refine ⟨fun h ↦ ⟨g.sub x h.1, h.2⟩, ?_⟩
    rintro ⟨known, who⟩
    exact ⟨who ▸ g.mine j known, who⟩
  unfold History.countOf History.sentOf
  rw [eq]
  rfl

theorem index_key (creator : U) (hi : i ∈ g.seen) :
    g.index creator (key g creator i).1 (key g creator i).2 = some i := by
  let p := g.dag.past i
  let t := g.dag.atEvent i
  let a := (g.event i).author
  have subP : p ⊆ g.seen := g.closed i hi
  have subT : t ⊆ g.seen := g.dag.event_subset g.closed hi
  let pre := restrict g p subP (g.dag.past_closed i)
  let post := restrict g t subT (g.dag.event_closed i)
  have ext : pre.Extends post := restrict_mono _ _ _ _ (Finset.subset_insert ..)
  have grow : post.Extends g := restrict_extends ..
  have before : i ∉ pre.seen := g.dag.not_past i
  have m : i ∈ post.seen := Finset.mem_insert_self ..
  have more : post.authored a = insert i (pre.authored a) := by
    change History.authoredOf g.event (insert i p) a =
      insert i (History.authoredOf g.event p a)
    simp [History.authoredOf, Finset.filter_insert, a]
  have one : post.count creator a = pre.count creator a + 1 := by
    have fresh : i ∉ pre.authored a := fun k ↦ before ((pre.mem_authored _ _).mp k).1
    rw [History.count_eq, History.count_eq, History.length_sent, History.length_sent,
      more, Finset.card_insert_of_notMem fresh, Nat.add_assoc]
  obtain ⟨c, hit⟩ := History.index_complete creator m
  change post.index creator a c = some i at hit
  have hi := (History.index_bounds hit).2
  have lo : pre.count creator a < c := by
    by_contra! le
    rw [ext.index_of_le le] at hit
    exact before (History.index_sound hit).1
  have eq : c = pre.count creator a + 1 := by omega
  rw [eq] at hit
  exact grow.index_stable hit

theorem index_iff_key :
    g.index creator x n = some i ↔ i ∈ g.seen ∧ key g creator i = (x, n) := by
  constructor
  · intro hit
    have hi := (History.index_sound hit).1
    exact ⟨hi, History.index_unique (index_key creator hi) hit⟩
  · rintro ⟨hi, eq⟩
    have hit := index_key creator hi
    rw [eq] at hit
    exact hit

theorem key_injective (creator : U) (hi : i ∈ g.seen) (hj : j ∈ g.seen)
    (same : key g creator i = key g creator j) : i = j := by
  have old := index_key creator hi
  rw [same, index_key creator hj] at old
  exact (Option.some.inj old).symm

theorem key_stable (ext : g.Extends h) (creator : U) (hi : i ∈ g.seen) :
    key h creator i = key g creator i :=
  (index_iff_key.mp (ext.index_stable (index_key creator hi))).2

theorem local_resolve (sub : s ⊆ g.seen) (hc : g.dag.Closed s) :
    History.indexOf g.event s creator x n = some i ↔ i ∈ s ∧ key g creator i = (x, n) :=
  index_iff_key (g := restrict g s sub hc)

theorem fresh_key (g : History U) (creator : U) (a : Event U) :
    key (g.publish a) creator g.rank =
      (a.author, History.countOf g.event (g.inbox a.author) creator a.author + 1) := by
  rw [count_local]
  exact (index_iff_key.mp (g.index_publish_new creator a)).2

def address (st : Ledger.State U) (i : ℕ) : Name U :=
  st.owner.elim ((st.hist.event i).author, 0) fun v ↦ key st.hist v i

variable {st ft : Ledger.State U} {a : Event U} {r : Request U}

theorem address_iff (ok : Ledger.Valid st) :
    st.index x n = some i ↔ i ∈ st.hist.seen ∧ address st i = (x, n) := by
  cases own : st.owner with
  | none => simp [Ledger.State.index, own, ok.empty own]
  | some u => simp [Ledger.State.index, own, address, index_iff_key]

theorem address_injective (ok : Ledger.Valid st) (hi : i ∈ st.hist.seen)
    (hj : j ∈ st.hist.seen) (eq : address st i = address st j) : i = j := by
  cases own : st.owner with
  | none => simp [ok.empty own] at hi
  | some u =>
    simp only [address, own, Option.elim_some] at eq
    exact key_injective u hi hj eq

theorem address_stable (ok : Ledger.Valid st) (later : Ledger.Progress st ft)
    (hi : i ∈ st.hist.seen) : address ft i = address st i := by
  cases own : st.owner with
  | none => simp [ok.empty own] at hi
  | some u =>
    simp only [address, own, later.owner own, Option.elim_some]
    exact key_stable later.hist u hi

theorem published_address (sent : Ledger.plan st r = .publish a)
    (later : Ledger.Progress (Ledger.step st r) ft) :
    address ft st.hist.rank = (a.author, st.count a.author + 1) := by
  obtain ⟨owner, own, _⟩ := Ledger.publish_origin sent
  have id := later.index (Ledger.publish_index sent)
  have eq := later.owner (Ledger.owner_mono r own)
  rw [Ledger.State.index, eq] at id
  rw [address, eq]
  exact ((index_iff_key (g := ft.hist) (creator := owner) (x := a.author)
    (n := st.count a.author + 1) (i := st.hist.rank)).mp id).2

theorem address_author (st : Ledger.State U) (j : ℕ) :
    (address st j).1 = (st.hist.event j).author := by
  unfold address
  cases st.owner <;> rfl

end Proofs.BeeKEM.Variants.C1.Head.LocalName
