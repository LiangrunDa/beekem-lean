module

public import Proofs.BeeKEMVariants.D1.Protocol.Threshold

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head

open Boundary Threshold Roster

variable {U : Type} [LinearOrder U] {g : History U} {s t : View} {x : U} {i j : ℕ}

def Eligible (g : History U) (s : View) (x : U) : Prop :=
  x ∈ members g s ∧ tau g.dag g.event s x = 0

instance (g : History U) (s : View) (x : U) : Decidable (Eligible g s x) := by
  unfold Eligible
  infer_instance

theorem eligible_iff :
    Eligible g s x ↔ Active g.dag g.event s x ∧ removals g.event s x = ∅ := by
  rw [Eligible, mem_members, tau_zero]

theorem eligible_adds :
    Eligible g s x ↔ Adds g.event s x ∧ removals g.event s x = ∅ := by
  rw [eligible_iff]
  apply and_congr_left
  intro clean
  have z : tau g.dag g.event s x = 0 := tau_zero.mpr clean
  rw [Active, member_after (Prefix.empty _ _) z.symm, Finset.sdiff_empty]
  constructor
  · rintro ⟨k, hk, eq⟩
    exact ⟨k, (Finset.mem_filter.mp hk).1, eq⟩
  · rintro ⟨k, hk, eq⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, by rw [eq]; rfl⟩, eq⟩

def targets (g : History U) (s : View) : Finset U :=
  (s.filter fun j ↦ (target (g.event j)).isSome).image fun j ↦
    (target (g.event j)).getD (g.event j).author

theorem mem_targets :
    x ∈ targets g s ↔ ∃ j ∈ s, target (g.event j) = some x := by
  rw [targets, Finset.mem_image]
  constructor
  · rintro ⟨k, mk, rfl⟩
    obtain ⟨hk, h⟩ := Finset.mem_filter.mp mk
    refine ⟨k, hk, ?_⟩
    cases eq : target (g.event k) <;> simp [eq] at h ⊢
  · rintro ⟨k, hk, eq⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, by simp [eq]⟩, by simp [eq]⟩

theorem targets_card (g : History U) (s : View) : (targets g s).card ≤ s.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem Eligible.stays (old : Eligible g s x) (sub : s ⊆ t) :
    Eligible g t x ↔ x ∉ targets g (t \ s) := by
  obtain ⟨⟨k, hk, eq⟩, clean⟩ := eligible_adds.mp old
  rw [eligible_adds, mem_targets]
  constructor
  · rintro ⟨_, empty⟩ ⟨j, hj, rm⟩
    have hit : j ∈ removals g.event t x :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, rm⟩
    simp [empty] at hit
  · intro none
    refine ⟨⟨k, sub hk, eq⟩, Finset.eq_empty_of_forall_notMem ?_⟩
    intro j hj
    obtain ⟨mem, rm⟩ := Finset.mem_filter.mp hj
    apply none
    refine ⟨j, Finset.mem_sdiff.mpr ⟨mem, ?_⟩, rm⟩
    intro hs
    have hit : j ∈ removals g.event s x := Finset.mem_filter.mpr ⟨hs, rm⟩
    simp [clean] at hit

omit [LinearOrder U] in

theorem same_author (hc : g.dag.Closed s) (sub : s ⊆ g.seen) (old : j ∈ s)
    (new : i ∈ g.seen) (fresh : i ∉ s) (eq : (g.event j).author = (g.event i).author) :
    g.dag.atEvent j ⊆ g.dag.atEvent i := by
  have lt : j < i := by
    by_contra! le
    rcases le.eq_or_lt with rfl | h
    · exact fresh old
    exact fresh (hc j old (g.ordered i new j (sub old) h eq.symm))
  exact g.dag.event_subset (g.dag.event_closed i)
    (Finset.mem_insert_of_mem (g.ordered j (sub old) i new lt eq))

inductive Link where
  | real (j : ℕ)
  | note (n : ℕ)
  deriving DecidableEq

def read (d : DAG) (a : ℕ → View) : Link → View
  | .real j => d.atEvent j
  | .note n => a n

def expand (d : DAG) (a : ℕ → View) : List Link → View
  | [] => ∅
  | r :: rs => read d a r ∪ expand d a rs

variable {d : DAG} {a : ℕ → View} {rs : List Link}

theorem mem_expand :
    j ∈ expand d a rs ↔ ∃ r ∈ rs, j ∈ read d a r := by
  induction rs with
  | nil => simp [expand]
  | cons r rs ih => simp [expand, ih]

theorem expand_append (d : DAG) (a : ℕ → View) (rs vs : List Link) :
    expand d a (rs ++ vs) = expand d a rs ∪ expand d a vs := by
  induction rs with
  | nil => simp [expand]
  | cons r rs ih => simp [expand, ih, Finset.union_assoc]

structure Frame (U : Type) where
  keys : Finset U
  slot : U → ℕ
  z : List Link

namespace Frame

variable {b : Frame U} {w : Finset U}

def blank : Frame U := ⟨∅, fun _ ↦ 0, []⟩

def rows (b : Frame U) (xs : Finset U) : List Link :=
  (xs.sort (· ≤ ·)).map fun x ↦ .real (b.slot x)

def wire (b : Frame U) : List Link := b.rows b.keys ++ b.z

def count (b : Frame U) : ℕ := b.keys.card + b.z.length

def Good (g : History U) (s : View) (b : Frame U) : Prop :=
  ∀ x ∈ b.keys, (g.event (b.slot x)).author = x ∧ Eligible g s x

theorem length_rows (b : Frame U) (xs : Finset U) : (b.rows xs).length = xs.card := by
  simp [rows]

theorem length_wire (b : Frame U) : b.wire.length = b.count := by
  simp [wire, length_rows, count]

theorem Good.bound (ok : Good g s b) (short : b.z.length ≤ 2) :
    b.wire.length ≤ (members g s).card + 2 := by
  rw [length_wire, count]
  exact Nat.add_le_add (Finset.card_le_card (fun x hx ↦ (ok x hx).2.1)) short

theorem mem_rows :
    j ∈ expand d a (b.rows w) ↔ ∃ x ∈ w, j ∈ d.atEvent (b.slot x) := by
  simp only [mem_expand, rows, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨r, ⟨y, hy, rfl⟩, mem⟩
    exact ⟨y, hy, mem⟩
  · rintro ⟨y, hy, mem⟩
    exact ⟨_, ⟨y, hy, rfl⟩, mem⟩

theorem mem_wire :
    j ∈ expand d a b.wire ↔
    (∃ x ∈ b.keys, j ∈ d.atEvent (b.slot x)) ∨ j ∈ expand d a b.z := by
  rw [wire, expand_append, Finset.mem_union, mem_rows]

theorem slot_mem (hx : x ∈ b.keys) : b.slot x ∈ expand d a b.wire :=
  mem_wire.mpr (.inl ⟨x, hx, Finset.mem_insert_self ..⟩)

def lost (g : History U) (delta : View) (b : Frame U) : Finset U :=
  (targets g delta).filter fun x ↦ x ∈ b.keys

theorem lost_sub (g : History U) (delta : View) (b : Frame U) : b.lost g delta ⊆ b.keys :=
  fun _ m ↦ (Finset.mem_filter.mp m).2

theorem lost_card (g : History U) (delta : View) (b : Frame U) :
    (b.lost g delta).card ≤ delta.card :=
  (Finset.card_filter_le _ _).trans (targets_card g delta)

def shift (b : Frame U) (w : Finset U) : Frame U :=
  ⟨b.keys \ w, b.slot, b.z ++ b.rows w⟩

theorem Good.shift (ok : Good g s b) (sub : s ⊆ t) :
    Good g t (b.shift (b.lost g (t \ s))) := by
  intro y hy
  obtain ⟨old, keep⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨au, el⟩ := ok y old
  exact ⟨au, (el.stays sub).mpr fun hit ↦ keep (Finset.mem_filter.mpr ⟨hit, old⟩)⟩

theorem shift_view (hw : w ⊆ b.keys) :
    expand d a (b.shift w).wire = expand d a b.wire := by
  ext j
  rw [mem_wire, mem_wire]
  simp only [shift, expand_append, Finset.mem_union, mem_rows, Finset.mem_sdiff]
  constructor
  · rintro (⟨y, ⟨hy, _⟩, hit⟩ | rest | ⟨y, hy, hit⟩)
    · exact .inl ⟨y, hy, hit⟩
    · exact .inr rest
    · exact .inl ⟨y, hw hy, hit⟩
  · rintro (⟨y, hy, hit⟩ | rest)
    · by_cases mem : y ∈ w
      · exact .inr (.inr ⟨y, mem, hit⟩)
      · exact .inl ⟨y, ⟨hy, mem⟩, hit⟩
    · exact .inr (.inl rest)

theorem shift_z (b : Frame U) (w : Finset U) :
    (b.shift w).z.length = b.z.length + w.card := by
  simp [shift, length_rows]

theorem shift_count (hw : w ⊆ b.keys) : (b.shift w).count = b.count := by
  rw [count, shift_z, count]
  have eq := Finset.card_sdiff_add_card_eq_card hw
  simp only [shift]
  omega

def add (b : Frame U) (g : History U) (t : View) (i : ℕ) : Frame U :=
  let x := (g.event i).author
  if Eligible g t x then
    ⟨insert x b.keys, Function.update b.slot x i, b.z⟩
  else
    ⟨b.keys, b.slot, Link.real i :: b.z⟩

theorem Good.add (ok : Good g t b) (i : ℕ) : Good g t (b.add g t i) := by
  unfold Frame.add
  dsimp only
  split
  · rename_i live
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | old
    · simp [live]
    · by_cases eq : y = (g.event i).author
      · simp [eq, live]
      · simpa only [Function.update_of_ne eq] using ok y old
  · exact ok

theorem add_sizes (b : Frame U) (g : History U) (t : View) (i : ℕ) :
    1 ≤ (b.add g t i).count ∧ (b.add g t i).count ≤ b.count + 1 ∧
      (b.add g t i).z.length ≤ b.z.length + 1 := by
  unfold add
  dsimp only
  split
  · have pos := Finset.card_pos.mpr
      (show (insert (g.event i).author b.keys).Nonempty from ⟨_, Finset.mem_insert_self ..⟩)
    have le := Finset.card_insert_le (g.event i).author b.keys
    simp only [count]
    omega
  · simp only [count, List.length_cons]
    omega

theorem add_view (ok : Good g t b) (hc : g.dag.Closed s) (sub : s ⊆ g.seen)
    (old : expand g.dag a b.wire ⊆ s) (new : i ∈ g.seen) (fresh : i ∉ s) :
    expand g.dag a (b.add g t i).wire = expand g.dag a b.wire ∪ g.dag.atEvent i := by
  ext j
  unfold add
  dsimp only
  split
  · rw [mem_wire, Finset.mem_union, mem_wire]
    simp only [Finset.mem_insert]
    constructor
    · rintro (⟨x, hx, mem⟩ | rest)
      · by_cases eq : x = (g.event i).author
        · exact .inr (by simpa only [eq, Function.update_self] using mem)
        · exact .inl (.inl ⟨x, hx.resolve_left eq,
            by simpa only [Function.update_of_ne eq] using mem⟩)
      · exact .inl (.inr rest)
    · rintro ((⟨x, hx, mem⟩ | rest) | mem)
      · by_cases eq : x = (g.event i).author
        · have same := ((ok x hx).1).trans eq
          have inc := same_author hc sub (old (slot_mem hx)) new fresh same
          exact .inl ⟨x, .inl eq, by rw [eq, Function.update_self]; exact inc mem⟩
        · exact .inl ⟨x, .inr hx, by rw [Function.update_of_ne eq]; exact mem⟩
      · exact .inr rest
      · exact .inl ⟨_, .inl rfl, by rw [Function.update_self]; exact mem⟩
  · rw [mem_wire, Finset.mem_union, mem_wire]
    simp only [expand, read, Finset.mem_union]
    rw [or_assoc, @or_comm (j ∈ g.dag.atEvent i)]

end Frame

structure Note (U Sig : Type) where
  signer : U
  seq : ℕ
  body : List Link
  tag : Sig

abbrev Sign (U Sig : Type) := U → ℕ → List Link → Sig
abbrev Verify (U Sig : Type) := U → ℕ → List Link → Sig → Prop
abbrev Archive (U Sig : Type) := List (Note U Sig)

variable {Sig : Type} {sign : Sign U Sig} {log : Archive U Sig} {y : U}

def archive (d : DAG) : Archive U Sig → ℕ → View
  | [] => fun _ ↦ ∅
  | p :: ps => Function.update (archive d ps) ps.length (expand d (archive d ps) p.body)

def signBody (sign : Sign U Sig) (y : U) (log : Archive U Sig) (rs : List Link) : Note U Sig :=
  ⟨y, log.length, rs, sign y log.length rs⟩

def InScope (s : View) (n : ℕ) : Link → Prop
  | .real j => j ∈ s
  | .note k => k < n

inductive Signed (sign : Sign U Sig) (y : U) (s : View) : Archive U Sig → Prop
  | nil : Signed sign y s []
  | cons {ps : Archive U Sig} {body : List Link} (tail : Signed sign y s ps)
      (many : 3 ≤ body.length) (safe : ∀ r ∈ body, InScope s ps.length r) :
      Signed sign y s (signBody sign y ps body :: ps)

omit [LinearOrder U] in
theorem Signed.authentic (ok : Signed sign y s log) (verify : Verify U Sig)
    (complete : ∀ u k rs, verify u k rs (sign u k rs)) :
    ∀ p ∈ log, p.signer = y ∧ verify y p.seq p.body p.tag := by
  induction ok with
  | nil => simp
  | cons tail many safe ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | rest
    · exact ⟨rfl, complete ..⟩
    · exact ih p rest

theorem InScope.mono {m n : ℕ} {r : Link} (safe : InScope s m r)
    (sub : s ⊆ t) (le : m ≤ n) : InScope t n r := by
  cases r with
  | real j => exact sub safe
  | note k => exact Nat.lt_of_lt_of_le safe le

omit [LinearOrder U] in
theorem Signed.mono (ok : Signed sign y s log) (sub : s ⊆ t) : Signed sign y t log := by
  induction ok with
  | nil => exact .nil
  | cons tail many safe ih =>
    exact .cons ih many fun r hr ↦ (safe r hr).mono sub le_rfl

def digits : Archive U Sig → ℕ
  | [] => 0
  | p :: ps => p.body.length + digits ps

omit [LinearOrder U] in
theorem Signed.triples (ok : Signed sign y s log) : 3 * log.length ≤ digits log := by
  induction ok with
  | nil => simp [digits]
  | cons tail many safe ih =>
    simp only [List.length_cons, digits, signBody]
    omega

def Frame.Earlier (b : Frame U) (n : ℕ) : Prop := ∀ k, Link.note k ∈ b.z → k < n

namespace Frame

variable {n : ℕ} {b : Frame U}

theorem Earlier.shift (old : b.Earlier n) (w : Finset U) :
    (b.shift w).Earlier n := by
  intro k hk
  rcases List.mem_append.mp hk with prior | moved
  · exact old k prior
  · simp [rows] at moved

theorem Earlier.add (old : b.Earlier n) (g : History U) (t : View) (i : ℕ) :
    (b.add g t i).Earlier n := by
  intro k hk
  apply old
  unfold Frame.add at hk
  dsimp only at hk
  split at hk
  · exact hk
  · simpa using hk

theorem Earlier.scope (old : b.Earlier n) (eq : expand d a b.wire = s) :
    ∀ r ∈ b.z, InScope s n r := by
  intro r hr
  cases r with
  | note k => exact old k hr
  | real j =>
    change j ∈ s
    rw [← eq, mem_wire]
    exact .inr (mem_expand.mpr ⟨.real j, hr, Finset.mem_insert_self ..⟩)

end Frame

structure State (U Sig : Type) where
  top : Frame U
  files : Archive U Sig

namespace State

variable {q : State U Sig}

def empty : State U Sig := ⟨.blank, []⟩

def view (g : History U) (q : State U Sig) : View :=
  expand g.dag (archive g.dag q.files) q.top.wire

structure Sound (sign : Sign U Sig) (y : U) (g : History U) (s : View)
    (q : State U Sig) : Prop where
  sub : s ⊆ g.seen
  closed : g.dag.Closed s
  rows : q.top.Good g s
  earlier : q.top.Earlier q.files.length
  papers : Signed sign y s q.files
  exactView : q.view g = s

structure Valid (sign : Sign U Sig) (y : U) (g : History U) (s : View)
    (q : State U Sig) : Prop extends Sound sign y g s q where
  short : q.top.z.length ≤ 2

theorem initial (sign : Sign U Sig) (y : U) (g : History U) :
    Valid sign y g ∅ empty where
  sub := Finset.empty_subset _
  closed := by simp [DAG.Closed]
  rows := by simp [Frame.Good, empty, Frame.blank]
  earlier := by simp [Frame.Earlier, empty, Frame.blank]
  papers := .nil
  exactView := by simp [view, empty, Frame.blank, Frame.wire, Frame.rows, expand]
  short := by simp [empty, Frame.blank]

theorem Valid.budget (ok : Valid sign y g s q) :
    q.top.wire.length ≤ (members g s).card + 2 :=
  ok.rows.bound ok.short

def compact (sign : Sign U Sig) (y : U) (q : State U Sig) : State U Sig :=
  if q.top.z.length ≤ 2 then q else
    ⟨{q.top with z := [.note q.files.length]}, signBody sign y q.files q.top.z :: q.files⟩

theorem compact_view (sign : Sign U Sig) (y : U) (g : History U) (q : State U Sig) :
    (q.compact sign y).view g = q.view g := by
  unfold compact
  split
  · rfl
  · ext j
    rw [view, view, Frame.mem_wire, Frame.mem_wire]
    simp [expand, read, archive, signBody]

theorem Sound.compact (ok : Sound sign y g s q) : Valid sign y g s (q.compact sign y) := by
  have eq := (compact_view sign y g q).trans ok.exactView
  unfold State.compact at eq ⊢
  split at eq
  · rename_i short
    rw [ite_eq_left short]
    exact ⟨ok, short⟩
  · rename_i many
    rw [ite_eq_right many]
    refine ⟨⟨ok.sub, ok.closed, ok.rows, ?_, ?_, eq⟩, by simp⟩
    · simp [Frame.Earlier]
    · exact .cons ok.papers (by omega) (ok.earlier.scope ok.exactView)

omit [LinearOrder U] in
theorem compact_volume (sign : Sign U Sig) (y : U) (q : State U Sig) :
    let r := q.compact sign y
    q.files.length ≤ r.files.length ∧ r.files.length ≤ q.files.length + 1 ∧
      digits r.files ≤ digits q.files + q.top.z.length ∧
      digits r.files + r.top.count + q.files.length =
        digits q.files + q.top.count + r.files.length := by
  dsimp only
  unfold compact
  split
  · omega
  · simp only [List.length_cons, List.length_nil, digits, signBody, Frame.count]
    omega

omit [LinearOrder U] in
theorem compact_pos (sign : Sign U Sig) (y : U) (q : State U Sig)
    (pos : 1 ≤ q.top.count) : 1 ≤ (q.compact sign y).top.count := by
  unfold compact
  split
  · exact pos
  · simp [Frame.count]

end State

def concurrent (g : History U) (s : View) (i : ℕ) : ℕ :=
  if s ⊆ g.dag.past i then 0 else 1

def joined (g : History U) (s : View) (i : ℕ) : View :=
  s ∪ g.dag.atEvent i

def debt (g : History U) (s : View) (i : ℕ) : ℕ :=
  (g.dag.past i \ s).card

omit [LinearOrder U] in
theorem joined_closed (hc : g.dag.Closed s) (i : ℕ) : g.dag.Closed (joined g s i) := by
  intro j hj
  rcases Finset.mem_union.mp hj with old | more
  · exact (hc j old).trans Finset.subset_union_left
  · exact (g.dag.event_closed i j more).trans Finset.subset_union_right

omit [LinearOrder U] in
theorem joined_sub (sub : s ⊆ g.seen) (new : i ∈ g.seen) : joined g s i ⊆ g.seen :=
  Finset.union_subset sub (g.dag.event_subset g.closed new)

omit [LinearOrder U] in
theorem delta_card (g : History U) (s : View) (i : ℕ) :
    (joined g s i \ s).card ≤ debt g s i + 1 := by
  apply le_trans _ (Finset.card_insert_le i (g.dag.past i \ s))
  apply Finset.card_le_card
  intro j hj
  obtain ⟨inc, out⟩ := Finset.mem_sdiff.mp hj
  rcases Finset.mem_insert.mp ((Finset.mem_union.mp inc).resolve_left out) with eq | prev
  · exact Finset.mem_insert.mpr (.inl eq)
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_sdiff.mpr ⟨prev, out⟩))

omit [LinearOrder U] in
theorem debt_zero (ready : g.dag.past i ⊆ s) : debt g s i = 0 := by
  rw [debt, Finset.sdiff_eq_empty_iff_subset.mpr ready, Finset.card_empty]

namespace Frame

variable {b : Frame U}

def basis (g : History U) (s : View) (i : ℕ) (b : Frame U) : Frame U :=
  if s ⊆ g.dag.past i then blank else b.shift (b.lost g (joined g s i \ s))

theorem Good.basis (ok : Good g s b) (i : ℕ) :
    Good g (joined g s i) (b.basis g s i) := by
  unfold Frame.basis
  split
  · simp [Good, blank]
  · exact ok.shift Finset.subset_union_left

theorem Earlier.basis {n : ℕ} (old : b.Earlier n) (g : History U) (s : View) (i : ℕ) :
    (b.basis g s i).Earlier n := by
  unfold Frame.basis
  split
  · simp [Earlier, blank]
  · exact old.shift _

theorem basis_view (eq : expand g.dag a b.wire = s) (i : ℕ) :
    expand g.dag a (b.basis g s i).wire ⊆ s ∧
    expand g.dag a (b.basis g s i).wire ∪ g.dag.atEvent i = joined g s i := by
  unfold basis
  split
  · rename_i sub
    have inside : s ⊆ g.dag.atEvent i := sub.trans (Finset.subset_insert _ _)
    simp [blank, wire, rows, expand, joined, Finset.union_eq_right.mpr inside]
  · rw [shift_view (lost_sub ..), eq]
    exact ⟨Finset.Subset.refl _, rfl⟩

theorem basis_count (g : History U) (s : View) (i : ℕ) (b : Frame U) :
    (b.basis g s i).count = if s ⊆ g.dag.past i then 0 else b.count := by
  unfold basis
  split
  · simp [count, blank]
  · exact shift_count (lost_sub ..)

theorem basis_short (g : History U) (s : View) (i : ℕ) (b : Frame U) :
    (b.basis g s i).z.length ≤ b.z.length + (debt g s i + 1) := by
  unfold basis
  split
  · simp [blank]
  · rw [shift_z]
    exact Nat.add_le_add_left ((lost_card _ _ _).trans (delta_card ..)) _

end Frame

namespace State

variable {q : State U Sig}

def prepare (g : History U) (s : View) (i : ℕ) (q : State U Sig) : State U Sig :=
  ⟨(q.top.basis g s i).add g (joined g s i) i, q.files⟩

def next (sign : Sign U Sig) (y : U) (g : History U) (s : View) (i : ℕ)
    (q : State U Sig) : State U Sig :=
  (q.prepare g s i).compact sign y

theorem Sound.prepare (ok : Sound sign y g s q) (new : i ∈ g.seen) (fresh : i ∉ s) :
    Sound sign y g (joined g s i) (q.prepare g s i) := by
  have good := ok.rows.basis i
  refine ⟨joined_sub ok.sub new, joined_closed ok.closed i, good.add i,
    (ok.earlier.basis g s i).add g (joined g s i) i, ok.papers.mono Finset.subset_union_left, ?_⟩
  obtain ⟨sub, eq⟩ := Frame.basis_view (g := g) (b := q.top) ok.exactView i
  exact (Frame.add_view good ok.closed ok.sub sub new fresh).trans eq

theorem Sound.next (ok : Sound sign y g s q) (new : i ∈ g.seen) (fresh : i ∉ s) :
    Valid sign y g (joined g s i) (q.next sign y g s i) :=
  (ok.prepare new fresh).compact

theorem Valid.fanIn (ok : Valid sign y g s q) (i : ℕ) :
    (q.prepare g s i).top.z.length ≤ debt g s i + 4 := by
  have base := Frame.basis_short g s i q.top
  have inc := ((q.top.basis g s i).add_sizes g (joined g s i) i).2.2
  have short := ok.short
  simp only [prepare]
  omega

theorem Valid.issue (ok : Valid sign y g s q) (i : ℕ) :
    let r := q.next sign y g s i
    r.files = q.files ∨
      ∃ rs, rs = (q.prepare g s i).top.z ∧ 3 ≤ rs.length ∧ rs.length ≤ debt g s i + 4 ∧
        r.files = signBody sign y q.files rs :: q.files := by
  dsimp only
  unfold next compact
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl, by omega, ok.fanIn i, rfl⟩

theorem Valid.ordinary (ok : Valid sign y g s q) (ready : g.dag.past i ⊆ s) :
    let r := q.next sign y g s i
    r.files.length ≤ q.files.length + 1 ∧ digits r.files ≤ digits q.files + 4 ∧
    (r.files = q.files ∨
      ∃ rs, 3 ≤ rs.length ∧ rs.length ≤ 4 ∧ r.files = signBody sign y q.files rs :: q.files) := by
  dsimp only
  have bounds := compact_volume sign y (q.prepare g s i)
  have max := ok.fanIn i
  rw [debt_zero ready, Nat.zero_add] at max
  refine ⟨bounds.2.1, bounds.2.2.1.trans (Nat.add_le_add_left max _), ?_⟩
  rcases ok.issue i with eq | ⟨rs, eq, le, _, msg⟩
  · exact .inl eq
  · exact .inr ⟨rs, le, eq ▸ max, msg⟩

theorem anchor (sign : Sign U Sig) (y : U) (q : State U Sig) (single : s ⊆ g.dag.past i) :
    (q.next sign y g s i).files = q.files ∧
      (q.next sign y g s i).top.wire = [.real i] := by
  by_cases live : Eligible g (joined g s i) (g.event i).author <;>
    simp [next, compact, prepare, Frame.basis, single, Frame.blank, Frame.add,
      live, Frame.wire, Frame.rows]

structure Account (q : State U Sig) (c : ℕ) : Prop where
  volume : digits q.files ≤ c + q.files.length
  spare : digits q.files + q.top.count ≤ c + q.files.length + 1

variable {c : ℕ}

omit [LinearOrder U] in
theorem Account.zero : Account (empty : State U Sig) 0 := by
  constructor <;> simp [empty, Frame.blank, Frame.count, digits]

theorem Account.next (paid : Account q c) (sign : Sign U Sig) (y : U)
    (g : History U) (s : View) (i : ℕ) :
    Account (q.next sign y g s i) (c + concurrent g s i) := by
  have size := (q.top.basis g s i).add_sizes g (joined g s i) i
  have pos : 1 ≤ (q.next sign y g s i).top.count :=
    compact_pos sign y (q.prepare g s i) size.1
  have inc : (q.prepare g s i).top.count ≤ (q.top.basis g s i).count + 1 := size.2.1
  have flow : digits (q.next sign y g s i).files + (q.next sign y g s i).top.count +
      q.files.length = digits q.files + (q.prepare g s i).top.count +
        (q.next sign y g s i).files.length :=
    (compact_volume sign y (q.prepare g s i)).2.2.2
  have vol := paid.volume
  have spare := paid.spare
  rw [Frame.basis_count] at inc
  unfold concurrent
  by_cases single : s ⊆ g.dag.past i
  · rw [ite_eq_left single] at inc ⊢
    constructor <;> omega
  · rw [ite_eq_right single] at inc ⊢
    constructor <;> omega

theorem Valid.totals (ok : Valid sign y g s q) (paid : Account q c) :
    2 * q.files.length ≤ c ∧ digits q.files ≤ c + q.files.length ∧
      digits q.files - q.files.length ≤ c := by
  have lower := ok.papers.triples
  have upper := paid.volume
  omega

end State

variable {h : History U}

theorem expand_congr {e : DAG} {a' : ℕ → View}
    (same : ∀ r ∈ rs, read d a r = read e a' r) :
    expand d a rs = expand e a' rs := by
  ext j
  rw [mem_expand, mem_expand]
  exact exists_congr fun r ↦ and_congr_right fun hr ↦ by rw [same r hr]

omit [LinearOrder U] in
theorem Signed.stable (ok : Signed sign y s log) (ext : g.Extends h) (sub : s ⊆ g.seen) :
    archive h.dag log = archive g.dag log := by
  induction ok with
  | nil => rfl
  | cons tail many safe ih =>
    simp only [archive, ih, signBody]
    congr 1
    apply expand_congr
    intro r hr
    cases r with
    | real k => exact ext.atEvent (sub (safe _ hr))
    | note k => rfl

omit [LinearOrder U] in
theorem Signed.sequence (ok : Signed sign y s log) :
    log.map Note.seq = (List.range log.length).reverse := by
  induction ok with
  | nil => rfl
  | cons tail many safe ih =>
    simp [List.range_succ, signBody, ih]

def Clean (g : History U) (s : View) : Prop :=
  ∀ j ∈ s, target (g.event j) = none

omit [LinearOrder U] in
theorem Clean.mono (ok : Clean g t) (sub : s ⊆ t) : Clean g s :=
  fun k hk ↦ ok k (sub hk)

theorem Clean.targets_empty (ok : Clean g s) : targets g s = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨j, hj, eq⟩ := mem_targets.mp hz
  simp [ok j hj] at eq

theorem Clean.eligible (ok : Clean g t) (sub : s ⊆ t) (act : Active g.dag g.event s x) :
    Eligible g t x := by
  have none : removals g.event s x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hj
    simp [ok j (sub mem)] at eq
  have old := eligible_iff.mpr ⟨act, none⟩
  exact (old.stays sub).mpr (by rw [(ok.mono Finset.sdiff_subset).targets_empty]; simp)

namespace State

variable {q : State U Sig}

theorem Valid.extend (ok : Valid sign y g s q) (ext : g.Extends h) : Valid sign y h s q := by
  have inside (x : U) (hx : x ∈ q.top.keys) : q.top.slot x ∈ g.seen := by
    apply ok.sub
    rw [← ok.exactView]
    exact Frame.slot_mem hx
  refine ⟨⟨ok.sub.trans ext.seen, ext.closed ok.sub ok.closed, ?_,
    ok.earlier, ok.papers, ?_⟩, ok.short⟩
  · intro x hx
    obtain ⟨eq, el⟩ := ok.rows x hx
    rw [ext.event _ (inside x hx), Eligible, mem_members, ext.active ok.sub, tau_stable ext ok.sub]
    exact ⟨eq, mem_members.mp el.1, el.2⟩
  · refine Eq.trans ?_ ok.exactView
    unfold view
    rw [ok.papers.stable ext ok.sub]
    apply expand_congr
    intro r hr
    cases r with
    | note k => rfl
    | real k =>
      apply ext.atEvent
      apply ok.sub
      rw [← ok.exactView]
      exact mem_expand.mpr ⟨.real k, hr, Finset.mem_insert_self ..⟩

theorem clean_step (sign : Sign U Sig) (y : U) (emptyZ : q.top.z = [])
    (clear : Clean g (joined g s i))
    (active : Active g.dag g.event (g.dag.atEvent i) (g.event i).author) :
    (q.next sign y g s i).top.z = [] ∧ (q.next sign y g s i).files = q.files := by
  have el := clear.eligible Finset.subset_union_right active
  have gone := (clear.mono (Finset.sdiff_subset (t := s))).targets_empty
  have base : (q.top.basis g s i).z = [] := by
    unfold Frame.basis
    split
    · rfl
    · simp [Frame.shift, Frame.lost, gone, Frame.rows, emptyZ]
  have z : (q.prepare g s i).top.z = [] := by
    simp [prepare, Frame.add, el, base]
  have short : (q.prepare g s i).top.z.length ≤ 2 := by simp [z]
  rw [next, compact, ite_eq_left short]
  exact ⟨z, rfl⟩

def Canonical (g : History U) (s : View) (q : State U Sig) : Prop :=
  (s = ∅ → q.top.wire = []) ∧ ∀ j, s = g.dag.atEvent j → q.top.wire = [.real j]

theorem initial_canonical (g : History U) : Canonical g ∅ (empty : State U Sig) := by
  constructor
  · simp [empty, Frame.blank, Frame.wire, Frame.rows]
  · intro j eq
    have mem : j ∈ (∅ : View) := eq.symm ▸ (show j ∈ g.dag.atEvent j from Finset.mem_insert_self ..)
    exact (Finset.notMem_empty _ mem).elim

theorem Canonical.extend (ok : Canonical g s q) (ext : g.Extends h) (sub : s ⊆ g.seen) :
    Canonical h s q := by
  refine ⟨ok.1, fun j eq ↦ ok.2 j ?_⟩
  have mem : j ∈ s := by rw [eq]; exact Finset.mem_insert_self ..
  exact eq.trans (ext.atEvent (sub mem))

theorem canonical_next (sign : Sign U Sig) (y : U) (q : State U Sig)
    (hc : g.dag.Closed s) (fresh : i ∉ s) :
    Canonical g (joined g s i) (q.next sign y g s i) := by
  have mem : i ∈ joined g s i :=
    Finset.mem_union.mpr (.inr (Finset.mem_insert_self ..))
  constructor
  · intro emptySet
    simp [emptySet] at mem
  intro j eq
  have hj : j ∈ joined g s i := by rw [eq]; exact Finset.mem_insert_self ..
  rw [eq] at mem
  have same : i = j := by
    rcases Finset.mem_union.mp hj with old | new
    · exact (fresh (g.dag.event_subset hc old mem)).elim
    · rcases Finset.mem_insert.mp mem with yes | first
      · exact yes
      · rcases Finset.mem_insert.mp new with yes | second
        · exact yes.symm
        · exact ((g.dag.ranked first).not_gt (g.dag.ranked second)).elim
  subst j
  apply (anchor sign y q _).2
  intro k hk
  have hit : k ∈ g.dag.atEvent i := by
    rw [← eq]
    exact Finset.mem_union.mpr (.inl hk)
  exact (Finset.mem_insert.mp hit).resolve_left (by rintro rfl; exact fresh hk)

end State
end Proofs.BeeKEM.Variants.C1.Head

namespace Proofs.BeeKEM.Variants.C1.Head

open Boundary

variable {U Sig : Type} {d : DAG} {s : View} {sign : Sign U Sig}
  {y : U} {ps : Archive U Sig} {rs : List Link} {n : ℕ}

theorem expand_prior (safe : ∀ r ∈ rs, InScope s n r) (le : n ≤ ps.length)
    (p : Note U Sig) :
    expand d (archive d (p :: ps)) rs = expand d (archive d ps) rs := by
  apply expand_congr
  intro r hr
  cases r with
  | real j => rfl
  | note k =>
    have lt : k < ps.length := Nat.lt_of_lt_of_le (safe _ hr) le
    rw [read, read, archive, Function.update_of_ne lt.ne]

theorem Signed.readback (ok : Signed sign y s ps) (d : DAG) :
    ∀ p ∈ ps, p.seq < ps.length ∧ p.signer = y ∧ p.tag = sign y p.seq p.body ∧
      3 ≤ p.body.length ∧ (∀ r ∈ p.body, InScope s p.seq r) ∧
      archive d ps p.seq = expand d (archive d ps) p.body := by
  induction ok with
  | nil => simp
  | @cons tail body _ many safe ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · refine ⟨by simp [signBody], rfl, rfl, many, safe, ?_⟩
      simp only [signBody]
      rw [expand_prior safe le_rfl]
      simp [archive]
    · obtain ⟨lt, same, eq, size, prior, view⟩ := ih p old
      refine ⟨Nat.lt_succ_of_lt lt, same, eq, size, prior, ?_⟩
      rw [expand_prior prior lt.le, archive, Function.update_of_ne lt.ne, view]

variable {g : History U} {i : ℕ}

theorem anchor_by_card (fresh : i ∉ s) :
    s ⊆ g.dag.past i ↔ (joined g s i).card = (g.dag.past i).card + 1 := by
  have size : (g.dag.atEvent i).card = (g.dag.past i).card + 1 :=
    Finset.card_insert_of_notMem (g.dag.not_past i)
  rw [← size]
  constructor
  · intro sub
    have inc : s ⊆ g.dag.atEvent i := sub.trans (Finset.subset_insert ..)
    rw [joined, Finset.union_eq_right.mpr inc]
  · intro eq
    have whole : g.dag.atEvent i = joined g s i :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right eq.le
    intro j hj
    have hit : j ∈ g.dag.atEvent i := by rw [whole]; exact Finset.mem_union.mpr (.inl hj)
    exact (Finset.mem_insert.mp hit).resolve_left (by rintro rfl; exact fresh hj)

theorem ordinary_delta (fresh : i ∉ s) (ready : g.dag.past i ⊆ s) :
    joined g s i \ s = {i} := by
  ext j
  rw [Finset.mem_sdiff, joined, Finset.mem_union, DAG.atEvent, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h, out⟩
    exact (h.resolve_left out).resolve_right fun m ↦ out (ready m)
  · rintro rfl
    exact ⟨.inr (.inl rfl), fresh⟩

variable [LinearOrder U] {x : U} {q : State U Sig}

def Frame.pick (b : Frame U) (x : U) : Option ℕ :=
  if x ∈ b.keys then some (b.slot x) else none

theorem Frame.pick_basis (b : Frame U) (g : History U) (s : View) (i : ℕ) (x : U) :
    (b.basis g s i).pick x =
      if s ⊆ g.dag.past i ∨ x ∈ targets g (joined g s i \ s) then none else b.pick x := by
  by_cases anc : s ⊆ g.dag.past i
  · simp [Frame.basis, anc, Frame.blank, Frame.pick]
  by_cases old : x ∈ b.keys <;> by_cases rm : x ∈ targets g (joined g s i \ s) <;>
    simp [Frame.basis, Frame.shift, Frame.pick, Frame.lost, anc, old, rm]

theorem Frame.pick_add (b : Frame U) (g : History U) (s : View) (i : ℕ) (x : U) :
    (b.add g s i).pick x =
      if x = (g.event i).author ∧ Eligible g s x then some i else b.pick x := by
  by_cases el : Eligible g s (g.event i).author <;>
      by_cases eq : x = (g.event i).author
  · simp [Frame.add, Frame.pick, eq, el]
  · simp [Frame.add, Frame.pick, eq, el]
  · simp [Frame.add, Frame.pick, eq, el]
  · simp [Frame.add, Frame.pick, eq, el]

theorem State.pick_next (sign : Sign U Sig) (y : U) (g : History U) (s : View) (i : ℕ)
    (q : State U Sig) (x : U) :
    (q.next sign y g s i).top.pick x =
      if x = (g.event i).author ∧ Eligible g (joined g s i) x then some i else
      if s ⊆ g.dag.past i ∨ x ∈ targets g (joined g s i \ s) then none else q.top.pick x := by
  have eq : (q.next sign y g s i).top.pick x = (q.prepare g s i).top.pick x := by
    unfold State.next State.compact
    split <;> rfl
  rw [eq, State.prepare]
  simp only [Frame.pick_add, Frame.pick_basis]

def edits (g : History U) (s : View) (i : ℕ) : Finset U :=
  insert (g.event i).author (targets g (joined g s i \ s))

theorem edits_bound (g : History U) (s : View) (i : ℕ) :
    (edits g s i).card ≤ debt g s i + 2 := by
  have le := (targets_card g (joined g s i \ s)).trans (delta_card ..)
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ le)

theorem State.untouched (sign : Sign U Sig) (y : U) (q : State U Sig)
    (out : x ∉ edits g s i) :
    (q.next sign y g s i).top.pick x =
      if s ⊆ g.dag.past i then none else q.top.pick x := by
  have miss : x ≠ (g.event i).author ∧ x ∉ targets g (joined g s i \ s) := by
    simpa [edits] using out
  rw [State.pick_next]
  simp [miss.1, miss.2]

theorem ordinary_edits (fresh : i ∉ s) (ready : g.dag.past i ⊆ s) :
    edits g s i = insert (g.event i).author (targets g {i}) ∧ (edits g s i).card ≤ 2 := by
  have le := edits_bound g s i
  rw [debt_zero ready] at le
  exact ⟨by rw [edits, ordinary_delta fresh ready], le⟩

omit [LinearOrder U] in

theorem concurrent_iff (hc : g.dag.Closed s) (fresh : i ∉ s) :
    concurrent g s i = 1 ↔ g.dag.Fork (joined g s i) := by
  have self : i ∈ joined g s i :=
    Finset.mem_union.mpr (.inr (Finset.mem_insert_self ..))
  unfold concurrent
  split
  · rename_i sub
    have eq : joined g s i = g.dag.atEvent i :=
      Finset.union_eq_right.mpr (sub.trans (Finset.subset_insert ..))
    exact ⟨by simp, fun fork ↦ (fork.2 i self eq).elim⟩
  · rename_i miss
    refine ⟨fun _ ↦ ⟨⟨i, self⟩, ?_⟩, fun _ ↦ rfl⟩
    intro j hj eq
    rcases Finset.mem_union.mp hj with old | new
    · rw [eq] at self
      exact fresh (g.dag.event_subset hc old self)
    · apply miss
      intro k hk
      have mem : k ∈ joined g s i := Finset.mem_union.mpr (.inl hk)
      rw [eq] at mem
      have inEvent := g.dag.event_subset (g.dag.event_closed i) new mem
      exact (Finset.mem_insert.mp inEvent).resolve_left (by rintro rfl; exact fresh hk)

theorem ordinary_eligible (ready : g.dag.past i ⊆ s) :
    Eligible g (joined g s i) x ↔
      (x ∈ Roster.members g s ∨ g.event i = .join x) ∧
      (Threshold.removals g.event s x).card = 0 ∧ target (g.event i) ≠ some x := by
  have extra : Adds g.event (insert i s) x ↔ Adds g.event s x ∨ g.event i = .join x := by
    simp [Adds, or_comm]
  have no : Threshold.removals g.event (insert i s) x = ∅ ↔
      Threshold.removals g.event s x = ∅ ∧ target (g.event i) ≠ some x := by
    unfold Threshold.removals
    rw [Finset.filter_insert]
    by_cases hit : target (g.event i) = some x <;> simp [hit]
  rw [eligible_adds, joined, DAG.atEvent, Finset.union_insert, Finset.union_eq_left.mpr ready,
    extra, no, Finset.card_eq_zero, Roster.mem_members]
  by_cases clear : Threshold.removals g.event s x = ∅
  · have same := (eligible_adds (g := g) (s := s) (x := x)).symm.trans eligible_iff
    simp only [clear, and_true] at same
    rw [same]
  · simp [clear]

end Proofs.BeeKEM.Variants.C1.Head
