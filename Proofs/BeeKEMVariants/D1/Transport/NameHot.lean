module

public import Proofs.BeeKEMVariants.D1.Transport.NameReplay

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot

open Boundary

variable {U Sig : Type}

abbrev Authorize (U Sig : Type) := U → ℕ → List (Ref U) → Sig

def adapted (sign : Authorize U Sig) (f : ℕ → Name U) : Head.Sign U Sig :=
  fun y n rs ↦ sign y n (links f rs)

structure Local (U : Type) where
  table : U → Option (Name U)
  short : List (Ref U)
  serial : ℕ

structure Signal (U : Type) where
  id : Name U
  clear : Bool
  drops : Finset U
  eligible : Bool

def start : Local U := ⟨fun _ ↦ none, [], 0⟩

variable [LinearOrder U] {g : History U} {s : View} {i : ℕ}
  {q : Head.State U Sig} {f : ℕ → Name U} {b : Frame U}

def project (f : ℕ → Name U) (q : Head.State U Sig) : Local U :=
  ⟨fun x ↦ (q.top.pick x).map f, links f q.top.z, q.files.length⟩

theorem project_empty (f : ℕ → Name U) :
    project f (Head.State.empty : Head.State U Sig) = start := by
  simp [project, start, Head.State.empty, Frame.blank, Frame.pick, links]

def signal (f : ℕ → Name U) (g : History U) (s : View) (i : ℕ) : Signal U :=
  ⟨f i, decide (s ⊆ g.dag.past i), targets g (joined g s i \ s),
    decide (Eligible g (joined g s i) (g.event i).author)⟩

def ordinary (id : Name U) (e : Event U) (current past : ℕ)
    (active : Bool) (removed : ℕ) : Signal U :=
  ⟨id, decide (current = past), (target e).toFinset,
    (active || Policy.joined e.author e) && decide (removed = 0) &&
      decide (target e ≠ some e.author)⟩

theorem ordinary_eq (f : ℕ → Name U) (fresh : i ∉ s) (ready : g.dag.past i ⊆ s) :
    let x := (g.event i).author
    ordinary (f i) (g.event i) s.card (g.dag.past i).card
      (decide (x ∈ Roster.members g s)) (Threshold.removals g.event s x).card =
    signal f g s i := by
  have single : s.card = (g.dag.past i).card ↔ s ⊆ g.dag.past i := by
    constructor
    · intro eq
      exact (Finset.eq_of_subset_of_card_le ready eq.le).symm.subset
    · intro sub
      exact congrArg Finset.card (Finset.Subset.antisymm sub ready)
  have targetsEq : (target (g.event i)).toFinset = targets g (joined g s i \ s) := by
    ext x
    rw [ordinary_delta fresh ready, mem_targets]
    simp
  simp only [ordinary, signal, targetsEq, Signal.mk.injEq, true_and]
  constructor
  · exact Bool.eq_iff_iff.mpr (by simp [single])
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Policy.joined_iff,
      ordinary_eligible ready, and_assoc]

def imported (id : Name U) (batch : List (Event U)) (current past : ℕ)
    (active : Bool) (removed : ℕ) : Signal U :=
  ⟨id, decide (current = past + 1), (batch.filterMap target).toFinset,
    active && decide (removed = 0)⟩

theorem imported_eq (f : ℕ → Name U) (fresh : i ∉ s) {ids : List ℕ}
    (all : ids.toFinset = joined g s i \ s) :
    let x := (g.event i).author
    let t := joined g s i
    imported (f i) (ids.map g.event) t.card (g.dag.past i).card
      (decide (x ∈ Roster.members g t)) (Threshold.removals g.event t x).card =
    signal f g s i := by
  have targetsEq : ((ids.map g.event).filterMap target).toFinset = targets g (joined g s i \ s) := by
    ext y
    rw [← all, mem_targets]
    simp
  simp only [imported, signal, targetsEq, Signal.mk.injEq, true_and]
  constructor
  · exact Bool.eq_iff_iff.mpr (by simp [← anchor_by_card fresh])
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, eligible_iff, Roster.mem_members,
      Finset.card_eq_zero]

def patch (old : Local U) (m : Signal U) (x : U) : Option (Name U) :=
  if x = m.id.1 ∧ m.eligible then some m.id
  else if m.clear ∨ x ∈ m.drops then none else old.table x

def moved (old : Local U) (m : Signal U) : List (Ref U) :=
  let gone := m.drops.filter fun x ↦ (old.table x).isSome
  (gone.sort (· ≤ ·)).map fun x ↦ .inl ((old.table x).getD (x, 0))

def pending (old : Local U) (m : Signal U) : List (Ref U) :=
  let basis := if m.clear then [] else old.short ++ moved old m
  if m.eligible then basis else .inl m.id :: basis

def advance (sign : Authorize U Sig) (y : U) (old : Local U) (m : Signal U) :
    Local U × Option (Note U Sig) :=
  let z := pending old m
  if z.length ≤ 2 then (⟨patch old m, z, old.serial⟩, none)
  else
    (⟨patch old m, [.inr old.serial], old.serial + 1⟩,
      some ⟨y, old.serial, z, sign y old.serial z⟩)

theorem patch_eq (sign : Authorize U Sig) (y : U) (q : Head.State U Sig)
    (who : (f i).1 = (g.event i).author) (s : View) :
    patch (project f q) (signal f g s i) =
      (project f (q.next (adapted sign f) y g s i)).table := by
  funext x
  simp only [patch, project, signal, who, Head.State.pick_next, decide_eq_true_eq]
  by_cases eq : x = (g.event i).author
  · subst x
    split_ifs <;> rfl
  · simp only [eq, false_and, ite_false]
    split <;> rfl

theorem moved_eq (f : ℕ → Name U) (q : Head.State U Sig) (g : History U) (s : View) (i : ℕ) :
    moved (project f q) (signal f g s i) =
      links f (q.top.rows (q.top.lost g (joined g s i \ s))) := by
  have hit (x : U) : ((project f q).table x).isSome = true ↔ x ∈ q.top.keys := by
    by_cases h : x ∈ q.top.keys <;> simp [project, Frame.pick, h]
  let gone := q.top.lost g (joined g s i \ s)
  have eq : ((signal f g s i).drops.filter (fun x ↦ ((project f q).table x).isSome)) = gone :=
    Finset.filter_congr fun x _ ↦ hit x
  unfold moved
  dsimp only
  rw [eq]
  simp only [links, Frame.rows, List.map_map]
  apply List.map_congr_left
  intro x hx
  have mem := Frame.lost_sub g (joined g s i \ s) q.top ((Finset.mem_sort _).mp hx)
  simp [project, Frame.pick, mem, link]

theorem pending_eq (f : ℕ → Name U) (q : Head.State U Sig) (g : History U) (s : View) (i : ℕ) :
    pending (project f q) (signal f g s i) = links f (q.prepare g s i).top.z := by
  unfold pending
  rw [moved_eq]
  by_cases single : s ⊆ g.dag.past i <;>
      by_cases active : Eligible g (joined g s i) (g.event i).author <;>
    simp [Head.State.prepare, Frame.add, Frame.basis, Frame.blank, Frame.shift,
      project, signal, active, single, links, link]

theorem step_eq (sign : Authorize U Sig) (y : U) (q : Head.State U Sig)
    (who : (f i).1 = (g.event i).author) (s : View) :
    let z := advance sign y (project f q) (signal f g s i)
    let post := q.next (adapted sign f) y g s i
    z.1 = project f post ∧ (post.files.map (note f)) = z.2.toList ++ q.files.map (note f) := by
  have tab := patch_eq sign y q who s
  dsimp only
  unfold advance
  rw [pending_eq, tab]
  simp only [length_links, Head.State.next, Head.State.compact]
  split <;> exact ⟨rfl, rfl⟩

def bump (y : U) (old : ℕ) : Ledger.Decision U → ℕ
  | .create x => if y = x then 1 else old
  | .publish a => if y = a.author then old + 1 else old
  | _ => old

open Security

variable {st ft : Ledger.State U} {a : Event U} {r : Request U}

theorem counter (ok : Ledger.Valid st) (y : U) (r : Request U) :
    (Ledger.step st r).count y = bump y (st.count y) (Ledger.plan st r) := by
  change (Ledger.nextOwner st (Ledger.plan st r)).elim 0
    (fun u ↦ (Ledger.nextHist st (Ledger.plan st r)).count u y) = _
  cases eq : Ledger.plan st r with
  | create x =>
    obtain ⟨_, none⟩ := Ledger.create_origin eq
    simp [Ledger.nextOwner, Ledger.nextHist, Ledger.State.count, none, bump, History.count_eq,
      History.length_sent, History.authored, History.authoredOf, ok.empty none, History.base]
  | publish e =>
    obtain ⟨_, own, _⟩ := Ledger.publish_origin eq
    simp [Ledger.nextOwner, Ledger.nextHist, Ledger.State.count, own, bump, History.count_publish]
  | receive x j =>
    cases own : st.owner <;>
      simp [Ledger.nextOwner, Ledger.nextHist, Ledger.State.count, own, bump]
  | _ => rfl

omit [LinearOrder U] in
theorem links_congr {f k : ℕ → Name U} {rs : List Link}
    (agree : ∀ i, Link.real i ∈ rs → f i = k i) : links f rs = links k rs := by
  unfold links
  apply List.map_congr_left
  intro a ha
  cases a with
  | real i => rw [link, link, agree i ha]
  | note n => rfl

theorem project_stable {sign : Head.Sign U Sig} {y : U}
    (ok : Head.State.Valid sign y g s q) {k : ℕ → Name U}
    (agree : ∀ i ∈ s, f i = k i) : project f q = project k q := by
  have tabs : (fun x ↦ (q.top.pick x).map f) = fun x ↦ (q.top.pick x).map k := by
    funext x
    by_cases hx : x ∈ q.top.keys
    · have inside : q.top.slot x ∈ s := by
        rw [← ok.exactView]
        exact Frame.slot_mem hx
      simp [Frame.pick, hx, agree _ inside]
    · simp [Frame.pick, hx]
  have short : links f q.top.z = links k q.top.z :=
    links_congr fun i hi ↦ agree i (ok.earlier.scope ok.exactView _ hi)
  unfold project
  rw [tabs, short]

def scanNames (old : Local U) : List U → List (Ref U) × ℕ
  | [] => (old.short, 0)
  | x :: xs =>
    let (tail, cost) := scanNames old xs
    match old.table x with
    | some a => (.inl a :: tail, cost + 1)
    | none => (tail, cost + 1)

theorem scan_eq (f : ℕ → Name U) (q : Head.State U Sig) (xs : List U) :
    scanNames (project f q) xs =
      (links f (Head.Trace.gather q.top xs).1, (Head.Trace.gather q.top xs).2) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [scanNames, ih, Head.Trace.gather]
    cases eq : q.top.pick y <;> simp [project, eq, links, link]

def sendSingle (x : U) (count : ℕ) (top : Name U) : Header U :=
  ⟨(x, count + 1), [.inl top]⟩

def sendMany (x : U) (count : ℕ) (old : Local U) (roster : List U) : Header U × ℕ :=
  let out := scanNames old roster
  (⟨(x, count + 1), out.1⟩, out.2)

theorem single {sign : Head.Sign U Sig} {c j : ℕ}
    (ok : Head.Trace.Tracked sign a.author st q c) (sent : Ledger.plan st r = .publish a)
    (later : Ledger.Progress (Ledger.step st r) ft)
    (one : st.hist.inbox a.author = st.hist.dag.atEvent j) :
    sendSingle a.author (st.count a.author) (address ft j) =
      header (address ft) ⟨a.author, st.hist.rank, q.top.wire⟩ := by
  simp [header, sendSingle, published_address sent later, ok.single.2 j one, links, link]

open BeeKEMVariants.Dynamic

theorem many {M : ℕ} {st ft : Ledger.State (Fin M)} {r : Request (Fin M)}
    {sign : Head.Sign (Fin M) Sig} {a : Event (Fin M)} {c : ℕ}
    {q : Head.State (Fin M) Sig}
    (ok : Head.Trace.Tracked sign a.author st q c) (sent : Ledger.plan st r = .publish a)
    (later : Ledger.Progress (Ledger.step st r) ft) :
    sendMany a.author (st.count a.author) (project (address ft) q)
      (Stage.ordered st.hist (st.hist.inbox a.author)) =
      (header (address ft) ⟨a.author, st.hist.rank, q.top.wire⟩,
        (Roster.members st.hist (st.hist.inbox a.author)).card) := by
  unfold sendMany
  rw [scan_eq, Head.Trace.linear_wire ok.valid.rows]
  simp [header, published_address sent later]

omit [LinearOrder U] in

theorem signature {sign : Authorize U Sig} {y : U} {ps : Archive U Sig}
    (signed : Signed (adapted sign f) y s ps) (n : Note U Sig)
    (mem : n ∈ ps.map (note f)) :
    n.signer = y ∧ n.tag = sign y n.seq n.body := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  exact signed.authentic (fun u k body tag ↦ tag = adapted sign f u k body)
    (fun _ _ _ ↦ rfl) p hp

end Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot
