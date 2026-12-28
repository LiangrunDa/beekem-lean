module

public import Proofs.BeeKEMVariants.D1.Protocol.Roster
public import Proofs.BeeKEMVariants.D1.Machine.Open

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Recovery

open BeeKEMVariants.Dynamic Heap
open Security IdealSecret PPT ScalarTransfer.KeyLaw
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Roster

variable {U α : Type} [DecidableEq U] {g h f : History U} {x y creator u : U}
  {i j k n v : Nat} {tag : Nat ↪ α} {t : Layout α} {a : Event U}
  {P : Nat → Suite} {bits : Nat → Nat} {S : Setup P bits} {W : Wire P}
  {C : Local} {z : Nat} {m q r : Nat → Nat}

def history (g : History U) (x : U) (sk : Nat → Word) : List (Nat × Word) :=
  ((rows g.event (g.inbox x) x).sort (· ≥ ·)).reverse.map (fun j ↦ (j, sk j))

def store (g : History U) (x : U) (k : Nat) (sk : Nat → Word) : List (Nat × Word) :=
  (Retention.last k).accumulate (history g x sk)

def ids (g : History U) (x : U) (k : Nat) : List Nat :=
  (Retention.last k).keep (rows g.event (g.inbox x) x)

theorem limit (g : History U) (x : U) (k : Nat) (sk : Nat → Word) :
    (store g x k sk).length ≤ k :=
  Retention.limited _ _

theorem store_initial (creator x : U) (k : Nat) (sk : Nat → Word) :
    store (History.empty creator) x k sk = [] := by
  have eq : rows (History.empty creator).event ((History.empty creator).inbox x) x = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i hi ↦
      Finset.notMem_empty i (Finset.mem_filter.mp hi).1
  simp [store, history, eq, Retention.accumulate]

theorem store_receive (g : History U) (y : U) (i : Nat) (x : U) (k : Nat) (sk : Nat → Word) :
    store (g.receive y i) x k sk = store g x k sk := by
  rw [store, store, history, history, History.receive_rows]

theorem store_publish (g : History U) (a : Event U) (x : U) (k : Nat) (sk : Nat → Word) :
    store (g.publish a) x k sk =
      if a.row = some x then
        (Retention.last k).registerKey (store g x k sk) (g.rank, sk g.rank)
      else store g x k sk := by
  have sub : rows g.event (g.inbox x) x ⊆ g.seen :=
    (Finset.filter_subset _ _).trans (g.sub x)
  unfold store history
  rw [History.publish_rows]
  split
  · rw [Finset.sort_insert (· ≥ ·) (fun _ h ↦ (g.before (sub h)).le)
      (fun h ↦ g.fresh (sub h))]
    simp [Retention.accumulate]
  · rfl

theorem store_eq (g : History U) (x : U) (k : Nat) (sk : Nat → Word) :
    store g x k sk = (ids g x k).map (fun j ↦ (j, sk j)) := by
  simp only [store, history, ids, Retention.accumulate_eq, Retention.trim, Retention.keep,
    List.map_reverse, List.reverse_reverse, List.map_take]

theorem store_encoded (S : Setup P bits) (z : Nat) (g : History U) (x : U) (k : Nat)
    (sk : Nat → (P z).SK) :
    store g x k (message S z ∘ sk) =
      ((Retention.last k).accumulate (stream (P := P z) sk (rows g.event (g.inbox x) x))).map
        (fun e ↦ (e.1, message S z e.2)) := by
  simp [store_eq, ids, Retention.keep, Retention.accumulate_eq, Retention.trim, stream,
    List.map_take, Function.comp_def]

theorem store_mem {sk : Nat → Word} {w : Word} :
    (j, w) ∈ store g x k sk ↔ j ∈ ids g x k ∧ sk j = w := by
  rw [store_eq]
  simp

private theorem lookup_map (sk : Nat → Word) (j : Nat) (xs : List Nat) :
    (xs.map fun i ↦ (i, sk i)).lookup j = if j ∈ xs then some (sk j) else none := by
  induction xs with
  | nil => simp
  | cons i tail ih =>
    by_cases eq : j = i
    · subst i
      simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr eq, eq, ih]

theorem lookup_store (g : History U) (x : U) (k : Nat) (sk : Nat → Word) (j : Nat) :
    (store g x k sk).lookup j = if j ∈ ids g x k then some (sk j) else none := by
  rw [store_eq, lookup_map]

theorem id_row (kept : j ∈ ids g x k) :
    j ∈ g.inbox x ∧ (g.event j).row = some x :=
  Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.mem_of_mem_take kept))

theorem store_congr {sk sk' : Nat → Word}
    (same : ∀ j ∈ ids g x k, sk j = sk' j) : store g x k sk = store g x k sk' := by
  rw [store_eq, store_eq]
  exact List.map_congr_left fun j hj ↦ congrArg (Prod.mk j) (same j hj)

theorem push_new (g : History U) (a : Event U) (x : U) (k : Nat)
    (sk : Nat → Word) (key : Word) :
    store (g.publish a) x k (Function.update sk g.rank key) =
      if a.row = some x then (Retention.last k).registerKey (store g x k sk) (g.rank, key)
      else store g x k sk := by
  have prev : store g x k (Function.update sk g.rank key) = store g x k sk := by
    apply store_congr
    intro j hj
    exact Function.update_of_ne (g.before (g.sub x (id_row hj).1)).ne _ _
  rw [store_publish, prev, Function.update_self]

def age (h : History U) (i : Nat) (x : U) : Nat :=
  (rows h.event (h.inbox x) x \ rows h.event (h.dag.atEvent i) x).card

theorem retained (ext : g.Extends h) (hi : i ∈ g.seen)
    (old : Active g.dag g.event (g.dag.atEvent i) x) :
    source old ∈ ids h x k ↔ age h i x < k := by
  have now := (ext.active_event hi).mpr old
  rw [ids, age, mine_rows h.sub h.mine, ← ext.source_eq hi old now]
  exact retained_iff h.closed (ext.seen hi) h.ordered now

theorem bound (ext : g.Extends h) (hi : i ∈ g.seen)
    (old : Active g.dag g.event (g.dag.atEvent i) x) :
    ((issued h.event (h.inbox x) x).card ≤ k ∨
      ∃ b, Bound g.event (g.dag.atEvent i) x b ∧
        ((issued h.event (h.inbox x) x).filter (b < ·)).card < k) ↔
      age h i x < k := by
  have now := (ext.active_event hi).mpr old
  rw [← retained ext hi old, ids, issued, mine_rows h.sub h.mine, ← ext.source_eq hi old now]
  have same (b : Nat) : Bound g.event (g.dag.atEvent i) x b ↔
      Bound h.event (h.dag.atEvent i) x b := by
    rw [Bound, Bound, issued, issued, ext.rows_event hi]
  simp only [same]
  exact bound_iff h.closed (ext.seen hi) now

def HasAddress (h : History U) (x : U) (k : Nat) (sk : Nat → Word)
    (tag : Nat ↪ α) (t : Layout α) : Prop :=
  ∃ j w, (j, w) ∈ store h x k sk ∧ (t 1).dep (tag j)

theorem owner (ext : g.Extends h) (hi : i ∈ g.seen) (kept : j ∈ ids h x k)
    (leaf : j ∈ roster g (g.dag.atEvent i)) :
    ∃ old : Active g.dag g.event (g.dag.atEvent i) x, j = source old := by
  obtain ⟨y, old, rfl⟩ := mem_event.mp leaf
  obtain ⟨inside, row⟩ := Finset.mem_filter.mp (source_mem old)
  have eq := (id_row kept).2
  rw [ext.event _ (g.dag.event_subset g.closed hi inside), row] at eq
  obtain rfl := Option.some.inj eq
  exact ⟨old, rfl⟩

theorem hasAddress_iff (ext : g.Extends h) (hi : i ∈ g.seen)
    (fit : Fits tag (roster g (g.dag.atEvent i)) n t) (pos : 0 < n) (sk : Nat → Word) :
    HasAddress h x k sk tag t ↔ Active g.dag g.event (g.dag.atEvent i) x ∧ age h i x < k := by
  constructor
  · rintro ⟨j, w, st, dep⟩
    have kept := (store_mem.mp st).1
    obtain ⟨y, old, eq⟩ := (fit.root_event pos _).mp dep
    have leaf : j ∈ roster g (g.dag.atEvent i) :=
      mem_event.mpr ⟨y, old, (tag.injective eq).symm⟩
    obtain ⟨act, rfl⟩ := owner ext hi kept leaf
    exact ⟨act, (retained ext hi act).mp kept⟩
  · rintro ⟨old, recent⟩
    exact ⟨source old, sk (source old), store_mem.mpr ⟨(retained ext hi old).mpr recent, rfl⟩,
      (fit.root_event pos _).mpr ⟨x, old, rfl⟩⟩

theorem path_iff (ext : g.Extends h) (hi : i ∈ g.seen)
    (fit : Fits tag (roster g (g.dag.atEvent i)) n t) (pos : 0 < n) (sk : Nat → Word)
    (header : Node α → Open.Header) (top : Open.Box) :
    (∃ j w, (j, w) ∈ store h x k sk ∧
      ∃ xs, Open.Passage header (tag j) (t 1) [top] xs) ↔
      Active g.dag g.event (g.dag.atEvent i) x ∧ age h i x < k := by
  simp only [← Open.passage_iff]
  exact hasAddress_iff ext hi fit pos sk

theorem snapshot_excludes {qs : List (Query U)} {ctr : Nat} {sk : Nat → Word} {w : Word}
    (old : g.Extends f) (snap : h.Extends f) (hi : i ∈ g.seen)
    (fit : Fits tag (roster g (g.dag.atEvent i)) n t) (pos : 0 < n)
    (log : Logged f.event f.seen qs) (safe : BeePred f.dag k qs)
    (asked : Query.challenge u ctr i ∈ qs)
    (exposed : Query.compromise x (h.inbox x) ∈ qs)
    (key : (j, w) ∈ store h x k sk) : ¬ (t 1).dep (tag j) := by
  intro dep
  obtain ⟨y, act, eq⟩ := (fit.root_event pos _).mp dep
  have now := (old.active_event hi).mpr act
  have known := old.seen hi
  have sub := (h.sub x).trans snap.seen
  have hc := snap.closed (h.sub x) (h.localClosed x)
  have kept := (store_mem.mp key).1
  have same : j = source now := (tag.injective eq).trans (old.source_eq hi act now).symm
  have ours := (id_row kept).2
  rw [← snap.event j (h.sub x (id_row kept).1), same,
    (Finset.mem_filter.mp (source_mem now)).2] at ours
  have sameUser : y = x := Option.some.inj ours
  subst y
  have visible : source now ∈ ((rotations (operationLog f.seen qs)
      (h.inbox x) x).sort (· ≥ ·)).take k := by
    rw [← log.rows_eq sub, snap.rows_eq (h.sub x), ← same]
    exact kept
  obtain ⟨b, upd, later, inside⟩ :=
    (safe.operations f.closed).rotation_separation hc (log.ordered f.ordered x)
      (operationLog.challenge.mpr ⟨asked, known⟩)
      (operationLog.compromise.mpr ⟨exposed, sub⟩) visible
      (Finset.mem_filter.mp (source_mem now)).1
  exact (f.dag.ranked later).not_ge
    ((log.latest_row f.closed known now).2.2 b inside (operationLog.update.mp upd).1)

def Index (tag : Nat ↪ α) (n : Nat) (t : Layout α) (pos : Nat → Option Nat) : Prop :=
  ∀ j v, pos j = some v ↔ v ∈ leaves n ∧ t v = .leaf (tag j)

def matchesLeaf [DecidableEq α] (a : α) : Node α → Bool
  | .leaf b => decide (b = a)
  | .fork .. => false

private theorem matchesLeaf_iff [DecidableEq α] (a : α) (b : Node α) :
    matchesLeaf a b = true ↔ b = .leaf a := by
  cases b <;> simp [matchesLeaf]

def scan [DecidableEq α] (tag : Nat ↪ α) (n : Nat) (t : Layout α) (j : Nat) : Option Nat :=
  ((leaves n).sort (· ≤ ·)).find? (fun v ↦ matchesLeaf (tag j) (t v))

theorem scan_correct [DecidableEq α] {s : View} (fit : Fits tag s n t) :
    Index tag n t (scan tag n t) := by
  have right (j v : Nat) (hit : scan tag n t j = some v) :
      v ∈ leaves n ∧ t v = .leaf (tag j) :=
    ⟨(Finset.mem_sort _).mp (List.mem_of_find?_eq_some hit),
      (matchesLeaf_iff _ _).mp (List.find?_some
        (p := fun i ↦ matchesLeaf (tag j) (t i)) hit)⟩
  intro j v
  refine ⟨right j v, ?_⟩
  rintro ⟨hv, he⟩
  cases found : scan tag n t j with
  | none =>
    exact False.elim ((List.find?_eq_none
      (p := fun i ↦ matchesLeaf (tag j) (t i))).mp found v ((Finset.mem_sort _).mpr hv)
      ((matchesLeaf_iff _ _).mpr he))
  | some w =>
    obtain ⟨hw, hw'⟩ := right j w found
    exact congrArg some (fit.inj hw hv (hw'.trans he.symm))

def read (C : Local) (z : Nat) (d : DAG) (event : Nat → Event U) (s : View)
    (i : Nat) (x : U) (pos : Nat → Option Nat) (p : Open.Slice)
    (keys : List (Nat × Word)) : Option (Word × Nat) :=
  if i ∈ s ∧ (event i).row.isSome then do
    let j ← latest event (s ∩ d.atEvent i) x
    let v ← pos j
    let sk ← keys.lookup j
    pure (Open.receive C z p v sk)
  else none

variable {pos : Nat → Option Nat}

theorem read_at (ext : g.Extends h) (hi : i ∈ g.seen) (got : i ∈ h.inbox x)
    (row : (g.event i).row = some u) (old : Active g.dag g.event (g.dag.atEvent i) x)
    (atv : pos (source old) = some v) (C : Local) (z : Nat) (p : Open.Slice)
    (sk : Nat → Word) (k : Nat) :
    read C z h.dag h.event (h.inbox x) i x pos p (store h x k sk) =
      if age h i x < k then some (Open.receive C z p v (sk (source old))) else none := by
  by_cases recent : age h i x < k <;>
    simp [read, got, ext.event i hi, row, ext.latest_inbox hi got old, atv, lookup_store,
      retained ext hi old, recent]

theorem read_iff (ext : g.Extends h) (hi : i ∈ g.seen)
    (fit : Fits tag (roster g (g.dag.atEvent i)) n t) (idx : Index tag n t pos)
    (C : Local) (z : Nat) (p : Open.Slice) (sk : Nat → Word) (x : U) (k : Nat) :
    (read C z h.dag h.event (h.inbox x) i x pos p (store h x k sk)).isSome = true ↔
      i ∈ h.inbox x ∧ (g.event i).row.isSome = true ∧
      Active g.dag g.event (g.dag.atEvent i) x ∧ age h i x < k := by
  constructor
  · intro success
    rw [read, ext.event i hi] at success
    split at success
    · rename_i gate
      cases latestEq : latest h.event (h.inbox x ∩ h.dag.atEvent i) x with
      | none => simp [latestEq] at success
      | some j =>
        cases placed : pos j with
        | none => simp [latestEq, placed] at success
        | some v =>
          obtain ⟨hv, atv⟩ := (idx j v).mp placed
          have kept : j ∈ ids h x k := by
            by_contra missing
            simp [latestEq, placed, lookup_store, missing] at success
          obtain ⟨act, eq⟩ := owner ext hi kept (fit.mem_of_leaf hv atv)
          rw [eq] at kept
          exact ⟨gate.1, gate.2, act, (retained ext hi act).mp kept⟩
    · contradiction
  · rintro ⟨got, row, active, recent⟩
    obtain ⟨u, eq⟩ := Option.isSome_iff_exists.mp row
    obtain ⟨v, hv, atv⟩ := fit.locate (mem_event.mpr ⟨x, active, rfl⟩)
    rw [read_at ext hi got eq active ((idx _ v).mpr ⟨hv, atv⟩), ite_eq_left recent]
    rfl

def leafWords {b : Nat} (tag : Nat ↪ α) (C : Local) (z : Nat) (d : Open.Tapes α b)
    (j : Nat) : Word :=
  (Open.pair C z (d.key (tag j))).2

variable (p : Frontier.Inputs S W m q r) (d : Open.Tapes α (S.pairs z).length)
  (J : Bits (bits z))

theorem actual_store (h : History U) (x : U) (k : Nat) (tag : Nat ↪ α) :
    store h x k (leafWords tag p.program z d) =
      ((Retention.last k).accumulate (stream (P := P z)
        (fun j ↦ (generate S z (d.key (tag j))).2) (rows h.event (h.inbox x) x))).map
          (fun e ↦ (e.1, message S z e.2)) := by
  rw [← store_encoded]
  have eq : leafWords tag p.program z d =
      message S z ∘ (fun j ↦ (generate S z (d.key (tag j))).2) := by
    funext j
    rw [leafWords, Open.pair_eq p.good.keys]
    rfl
  rw [eq]

theorem read_path (ext : g.Extends h) (hi : i ∈ g.seen) (got : i ∈ h.inbox x)
    (row : (g.event i).row = some u) (old : Active g.dag g.event (g.dag.atEvent i) x)
    (fit : Fits tag (roster g (g.dag.atEvent i)) n t) (idx : Index tag n t pos)
    (hv : v ∈ leaves n) (he : t v = .leaf (tag (source old)))
    (stored : Open.Slice) (sk : Nat → Word)
    (path : Open.route stored v = Open.route (Open.publish p.program z d t (List.ofFn J)) v)
    (birth : sk (source old) = leafWords tag p.program z d (source old)) (k : Nat) :
    read p.program z h.dag h.event (h.inbox x) i x pos stored (store h x k sk) =
      (if age h i x < k then some (List.ofFn J, Nat.log 2 v + 1) else none) ∧
      Nat.log 2 v + 1 ≤ Nat.clog 2 n + 1 := by
  obtain ⟨value, cost⟩ := Open.public_path d J p fit.wired hv he path
  rw [Open.route_length] at cost
  refine ⟨?_, cost⟩
  rw [read_at ext hi got row old ((idx _ v).mpr ⟨hv, he⟩), birth, leafWords,
    Open.pair_eq p.good.keys, Open.receive]
  exact congrArg (fun out ↦ if age h i x < k then some out else none) value

theorem read_old (ext : g.Extends h) (hi : i ∈ g.seen) (got : i ∈ h.inbox x)
    (row : (g.event i).row = some u) (old : Active g.dag g.event (g.dag.atEvent i) x)
    (fit : Fits tag (roster g (g.dag.atEvent i)) n t) (idx : Index tag n t pos) (k : Nat) :
    ∃ v ∈ leaves n, t v = .leaf (tag (source old)) ∧
      read p.program z h.dag h.event (h.inbox x) i x pos
        (Open.publish p.program z d t (List.ofFn J))
        (store h x k (leafWords tag p.program z d)) =
          (if age h i x < k then some (List.ofFn J, Nat.log 2 v + 1) else none) ∧
        Nat.log 2 v + 1 ≤ Nat.clog 2 n + 1 := by
  obtain ⟨v, hv, he⟩ := fit.locate (mem_event.mpr ⟨x, old, rfl⟩)
  exact ⟨v, hv, he, read_path p d J ext hi got row old fit idx hv he _ _ rfl rfl k⟩

theorem accepted_local (allow : Permit g creator (.update u) a)
    (ext : (g.publish a).Extends h) (fit : Fits tag (after g a) n t)
    (idx : Index tag n t pos) (x : U) (k : Nat) (stored : Open.Slice) (sk : Nat → Word)
    (paths : ∀ v ∈ leaves n,
      Open.route stored v = Open.route (Open.publish p.program z d t (List.ofFn J)) v)
    (births : ∀ j ∈ ids h x k, j ∈ after g a → sk j = leafWords tag p.program z d j) :
    let keys := store h x k sk
    let response := read p.program z h.dag h.event (h.inbox x) g.rank x pos stored keys
    keys.length ≤ k ∧
    (response.isSome = true ↔ g.rank ∈ h.inbox x ∧
      Active (g.publish a).dag (g.publish a).event (post g a) x ∧ age h g.rank x < k) ∧
    (∀ w c, response = some (w,c) → w = List.ofFn J ∧ 0 < c ∧ c ≤ Nat.clog 2 n + 1) := by
  intro keys response
  have hi : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
  have row : ((g.publish a).event g.rank).row = some u := by
    rw [History.publish_event]
    exact Policy.update_row allow
  have succ : response.isSome = true ↔ g.rank ∈ h.inbox x ∧
      Active (g.publish a).dag (g.publish a).event (post g a) x ∧ age h g.rank x < k := by
    dsimp only [response, keys]
    rw [read_iff ext hi fit idx, row]
    simp [post]
  refine ⟨limit .., succ, ?_⟩
  intro w c success
  obtain ⟨got, old, recent⟩ := succ.mp (by rw [success]; rfl)
  have leaf : source old ∈ after g a := mem_after.mpr ⟨x, old, rfl⟩
  obtain ⟨v, hv, he⟩ := fit.locate leaf
  have birth := births _ ((retained ext hi old).mpr recent) leaf
  obtain ⟨eq, cost⟩ := read_path p d J ext hi got row old fit idx hv he stored sk
    (paths v hv) birth k
  rw [ite_eq_left recent] at eq
  have result : (w, c) = (List.ofFn J, Nat.log 2 v + 1) :=
    Option.some.inj (success.symm.trans eq)
  exact ⟨(Prod.mk.inj result).1, (Prod.mk.inj result).2.symm ▸ Nat.succ_pos _,
    (Prod.mk.inj result).2.symm ▸ cost⟩

theorem accepted (allow : Permit g creator (.update u) a)
    (ext : (g.publish a).Extends h) (fit : Fits tag (after g a) n t)
    (idx : Index tag n t pos) (x : U) (k : Nat) :
    let keys := store h x k (leafWords tag p.program z d)
    let response := read p.program z h.dag h.event (h.inbox x) g.rank x pos
      (Open.publish p.program z d t (List.ofFn J)) keys
    keys.length ≤ k ∧
    (response.isSome = true ↔ g.rank ∈ h.inbox x ∧
      Active (g.publish a).dag (g.publish a).event (post g a) x ∧ age h g.rank x < k) ∧
    (∀ w c, response = some (w,c) → w = List.ofFn J ∧ 0 < c ∧ c ≤ Nat.clog 2 n + 1) :=
  accepted_local p d J allow ext fit idx x k _ _ (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem sender_now (allow : Permit g creator (.update u) a) (fit : Fits tag (after g a) n t)
    (idx : Index tag n t pos) (hk : 0 < k) :
    let now := g.publish a
    ∃ v ∈ leaves n, t v = .leaf (tag g.rank) ∧
      read p.program z now.dag now.event (now.inbox u) g.rank u pos
        (Open.publish p.program z d t (List.ofFn J))
        (store now u k (leafWords tag p.program z d)) =
          some (List.ofFn J, Nat.log 2 v + 1) ∧
      Nat.log 2 v + 1 ≤ Nat.clog 2 n + 1 := by
  intro now
  have eq := Event.author_of_row (Policy.update_row allow)
  have view : now.dag.atEvent g.rank = now.inbox u := by
    rw [← eq]
    exact g.publish_slice a
  have mem : g.rank ∈ now.inbox u := by
    rw [← view]
    exact Finset.mem_insert_self ..
  have hi := now.sub u mem
  have row : (now.event g.rank).row = some u := by
    rw [show now.event g.rank = a from g.publish_event a]
    exact Policy.update_row allow
  have old : Active now.dag now.event (now.dag.atEvent g.rank) u := by
    rw [← eq]
    exact author_active allow
  have recent : age now g.rank u < k := by
    simp [age, view, hk]
  obtain ⟨v, hv, he, result, cost⟩ :=
    read_old p d J (.refl now) hi mem row old fit idx k
  rw [source_self old row] at he
  rw [ite_eq_left recent] at result
  exact ⟨v, hv, he, result, cost⟩

end Proofs.BeeKEM.Variants.C1.D1Recovery
