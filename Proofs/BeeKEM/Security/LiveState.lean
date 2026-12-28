module

public import Proofs.BeeKEM.Security.LiveDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

structure Data (U Ω : Type) (P : Suite) (n : Nat) where
  anchor : U
  keys : Ω → Keys P
  initial : Ω → U → P.PK
  tape : Ω → U → Nat → Tape P
  encode : P.SK ↪ Bits n

structure State (U Ω : Type) [DecidableEq U] (P : Suite) where
  seed : Ω
  group : Option (Group U P)

structure Entry (U : Type) (P : Suite) where
  id : Nat
  author : U
  parents : View
  msg : Message U P

structure Snapshot (U : Type) (P : Suite) where
  seen : View
  count : Nat
  publicTree : Option (Tree U P)
  messages : List (Entry U P)
  held : List (P.PK × P.SK)

inductive Reply (U : Type) (P : Suite) where
  | ready (pki : U → P.PK)
  | denied
  | created (creator : U) (pk : P.PK)
  | published (count : Nat) (entry : Entry U P)
  | delivered (id : Nat)
  | snapshot (localView : Snapshot U P)

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}

namespace State

variable (s : State U Ω P)

def rank : Nat := s.group.elim 1 Group.rank

def index (u : U) (c : Nat) : Option Nat := s.group.bind fun g ↦ g.index u c

def count (u : U) : Nat := s.group.elim 0 fun g ↦ g.count u

def inbox (u : U) : View := s.group.elim ∅ fun g ↦ g.inbox u

theorem unique {u v : U} {c d i : Nat} (h : s.index u c = some i)
    (h' : s.index v d = some i) : (u, c) = (v, d) := by
  cases s with
  | mk _ group =>
    cases group with
    | none => contradiction
    | some g => exact g.index_unique h h'

end State

namespace Group

variable (g : Group U P) (u : U)

def entry (i : Nat) : Entry U P :=
  ⟨i, (g.whole.ops i).author, g.whole.net.dag.past i, g.whole.net.msg i⟩

def history : List (Entry U P) := ((g.inbox u).sort (· ≤ ·)).map g.entry

theorem mem_history (e : Entry U P) :
    e ∈ g.history u ↔ ∃ i ∈ g.inbox u, g.entry i = e := by
  simp [history]

theorem publish_entry (a : Action U P) (legal : a.Enabled (g.tree a.author)) :
    (g.publish a legal).entry g.rank =
      ⟨g.rank, a.author, g.inbox a.author, a.send g.whole.keys (g.tree a.author)⟩ := by
  change Entry.mk _ (g.actions a g.rank).author ((g.network a).dag.past g.rank)
    ((g.network a).msg g.rank) = _
  rw [g.actions_new, g.past_new, g.msg_new]

end Group

namespace Data

variable (D : Data U Ω P n) (s : State U Ω P)

def sample : Sample U P :=
  s.group.elim (Group.create D.anchor (D.initial s.seed D.anchor) (D.keys s.seed)).whole
    Group.whole

theorem present (i : Nat) (hi : i ∈ (D.sample s).seen) : 0 < i ∧ i < s.rank := by
  cases s with
  | mk _ group =>
    cases group with
    | none => exact False.elim (Finset.notMem_empty _ hi)
    | some g => exact ⟨g.positive i hi, g.before hi⟩

theorem resolves {u : U} {c i : Nat} (h : s.index u c = some i) :
    i ∈ (D.sample s).seen ∧ ((D.sample s).ops i).author = u := by
  cases s with
  | mk _ group =>
    cases group with
    | none => contradiction
    | some g => exact g.index_sound h

theorem indexed {i : Nat} (h : i ∈ (D.sample s).seen) :
    ∃ c, s.index ((D.sample s).ops i).author c = some i := by
  cases s with
  | mk _ group =>
    cases group with
    | none => exact False.elim (Finset.notMem_empty _ h)
    | some g => exact g.index_complete h

def pending (ω : Ω) (k : Nat) (u : U) : List (P.PK × P.SK) :=
  let p := D.initial ω u
  [(p, (D.keys ω).sk p)].take k

def personalKeys (k : Nat) (u : U) : List (P.PK × P.SK) :=
  match s.group with
  | none => D.pending s.seed k u
  | some g =>
    if g.whole.net.issued (g.inbox u) u = ∅ then D.pending s.seed k u
    else g.whole.net.wallet g.whole.keys (g.inbox u) u (.last k)

def snapshot (k : Nat) (u : U) : Snapshot U P where
  seen := s.inbox u
  count := s.count u
  publicTree := s.group.bind fun g ↦
    if g.whole.net.issued (g.inbox u) u = ∅ then none else some (g.tree u)
  messages := s.group.elim [] fun g ↦ g.history u
  held := D.personalKeys s k u

theorem snapshot_bound (k : Nat) (u : U) : (D.snapshot s k u).held.length ≤ k := by
  change (D.personalKeys s k u).length ≤ k
  unfold personalKeys
  split
  · exact List.length_take_le _ _
  · split
    · exact List.length_take_le _ _
    · exact Network.wallet_length _ _ _ _ _

theorem snapshot_wallet (k : Nat) (u : U) (g : Group U P) (hg : s.group = some g)
    (seen : (g.whole.net.issued (g.inbox u) u).Nonempty) :
    (D.snapshot s k u).held =
      g.whole.net.wallet g.whole.keys (g.inbox u) u (.last k) := by
  simp [snapshot, personalKeys, hg, seen.ne_empty]

def supplied (ω : Ω) (i : Nat) : Action U P → Prop
  | .add _ v p => p = D.initial ω v
  | .remove .. => True
  | .update u τ => τ = D.tape ω u i

structure Sourced : Prop where
  keys : (D.sample s).keys = D.keys s.seed
  initial : (D.sample s).net.initial = D.initial s.seed (D.sample s).net.creator
  action : ∀ i ∈ (D.sample s).seen, D.supplied s.seed i ((D.sample s).ops i)

structure Progress (t : State U Ω P) : Prop where
  seed : t.seed = s.seed
  extendsSample : Extends (D.sample s) (D.sample t)
  grows : s.rank ≤ t.rank
  inbox : ∀ u, s.inbox u ⊆ t.inbox u
  stable : ∀ u c i, s.index u c = some i → t.index u c = some i
  sourced : D.Sourced s → D.Sourced t

theorem Progress.refl : D.Progress s s :=
  ⟨rfl, .refl _, le_rfl, fun _ ↦ Finset.Subset.refl _, fun _ _ _ h ↦ h, id⟩

theorem Progress.trans {D : Data U Ω P n} {s t v : State U Ω P}
    (a : D.Progress s t) (b : D.Progress t v) : D.Progress s v :=
  ⟨b.seed.trans a.seed, a.extendsSample.trans b.extendsSample, a.grows.trans b.grows,
    fun u ↦ (a.inbox u).trans (b.inbox u), fun u c i h ↦ b.stable u c i (a.stable u c i h),
    fun h ↦ b.sourced (a.sourced h)⟩

variable (ω : Ω)

theorem empty_sourced : D.Sourced ⟨ω, none⟩ :=
  ⟨rfl, rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

def create (u : U) : Group U P := Group.create u (D.initial ω u) (D.keys ω)

theorem create_progress (u : U) : D.Progress ⟨ω, none⟩ ⟨ω, some (D.create ω u)⟩ :=
  ⟨rfl, Extends.empty rfl _, le_rfl, fun _ ↦ Finset.empty_subset _,
    fun _ _ _ h ↦ by contradiction, fun _ ↦
      ⟨rfl, rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩

variable (g : Group U P)

theorem publish_progress (a : Action U P) (legal : a.Enabled (g.tree a.author))
    (src : D.supplied ω g.rank a) :
    D.Progress ⟨ω, some g⟩ ⟨ω, some (g.publish a legal)⟩ := by
  refine ⟨rfl, g.publish_extends a legal, ?_, g.inbox_sub a,
    fun u _ _ h ↦ g.index_publish_stable u a legal h, ?_⟩
  · exact (Nat.le_succ g.rank).trans_eq (g.publish_rank a legal).symm
  · intro h
    refine ⟨h.keys, h.initial, ?_⟩
    intro i hi
    change D.supplied ω i (g.actions a i)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [g.actions_new]
      exact src
    · rw [g.actions_old a hi]
      exact h.action i hi

theorem receive_progress (x : U) (i : Nat) (hi : i ∈ g.whole.seen) :
    D.Progress ⟨ω, some g⟩ ⟨ω, some (g.receive x i hi)⟩ :=
  ⟨rfl, .refl _, le_rfl, g.inbox_merge x i, fun _ _ _ h ↦ h, fun h ↦
    ⟨h.keys, h.initial, h.action⟩⟩

end Data
end Proofs.BeeKEM.Security.Live
