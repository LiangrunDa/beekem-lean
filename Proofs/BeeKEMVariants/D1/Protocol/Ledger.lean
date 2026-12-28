module

public import Proofs.BeeKEMVariants.Common.Index
public import Proofs.BeeKEMVariants.D1.Protocol.Recovery
public import Proofs.BeeKEM.Security.CostPredicate

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Ledger

open Security

structure State (U : Type) where
  owner : Option U
  hist : History U
  used : View
  log : List (Query U)

inductive Decision (U : Type) where
  | deny
  | create (u : U)
  | publish (a : Event U)
  | receive (x : U) (i : Nat)
  | expose (x : U)
  | ask (challenge : Bool) (i : Nat)

variable {U : Type}

def init (anchor : U) : State U := ⟨none, History.empty anchor, ∅, []⟩

def State.inbox (s : State U) (x : U) : View := s.hist.inbox x

variable [DecidableEq U]

def State.index (s : State U) (u : U) (c : Nat) : Option Nat :=
  s.owner.bind fun creator ↦ s.hist.index creator u c

def State.count (s : State U) (u : U) : Nat :=
  s.owner.elim 0 fun creator ↦ s.hist.count creator u

def fetch (s : State U) (u : U) (c : Nat) : Option Nat :=
  s.owner.bind fun creator ↦ s.hist.readIndex creator u c s.used

def delivery (s : State U) (u : U) (c : Nat) (x : U) : Option Nat :=
  (s.index u c).filter fun i ↦
    Policy.ready s.hist.dag s.hist.event s.hist.seen s.hist.inbox i x

def permit (s : State U) (r : Request U) : Option (Event U) :=
  s.owner.bind fun creator ↦
    Policy.publish s.hist.dag s.hist.event s.hist.seen s.hist.inbox creator r

def plan (s : State U) : Request U → Decision U
  | .create u xs => if Policy.create s.owner u xs then .create u else .deny
  | .compromise x => .expose x
  | .challenge u c => (fetch s u c).elim .deny (.ask true)
  | .reveal u c => (fetch s u c).elim .deny (.ask false)
  | .deliver u c x => (delivery s u c x).elim .deny (.receive x)
  | r => (permit s r).elim .deny .publish

def nextHist (s : State U) : Decision U → History U
  | .publish a => s.hist.publish a
  | .receive x i => s.hist.receive x i
  | _ => s.hist

def nextOwner (s : State U) : Decision U → Option U
  | .create u => some u
  | _ => s.owner

def nextUsed (s : State U) : Decision U → View
  | .ask _ i => insert i s.used
  | _ => s.used

def number (s : State U) : Decision U → Nat
  | .publish _ => s.hist.rank
  | .receive _ i | .ask _ i => i
  | _ => 0

def op (s : State U) (r : Request U) (a : Decision U) : Nat :=
  match r with
  | .challenge u c | .reveal u c => (s.index u c).getD 0
  | _ => number s a

def observed (s : State U) (r : Request U) (a : Decision U) : View :=
  match r with
  | .compromise x => s.hist.inbox x
  | .challenge .. | .reveal .. => s.hist.seen
  | _ => match a with
    | .publish _ => (nextHist s a).seen
    | .receive x _ => (nextHist s a).inbox x
    | _ => ∅

def entry (s : State U) (r : Request U) (a : Decision U) : Query U :=
  r.record (⟨(), (), op s r a, observed s r a, false⟩ : Answer Unit Unit)

def commit (s : State U) (r : Request U) (a : Decision U) : State U where
  owner := nextOwner s a
  hist := nextHist s a
  used := nextUsed s a
  log := s.log ++ [entry s r a]

def step (s : State U) (r : Request U) : State U := commit s r (plan s r)

def run (s : State U) (rs : List (Request U)) : State U := rs.foldl step s

def check (s : State U) (k : Nat) : Bool := (Cost.check s.hist.dag k s.log).value

theorem check_iff (s : State U) (k : Nat) :
    check s k = true ↔ BeePred s.hist.dag k s.log :=
  Cost.check_iff _ _ _

variable {s t f : State U} {r : Request U} {a : Event U}
  {x y u creator : U} {i j c k : Nat} {b : Bool} {q : Query U}

theorem log_step (s : State U) (r : Request U) :
    (step s r).log = s.log ++ [entry s r (plan s r)] := rfl

theorem log_mono (r : Request U) (mem : q ∈ s.log) : q ∈ (step s r).log :=
  List.mem_append_left _ mem

theorem logged (s : State U) (r : Request U) :
    entry s r (plan s r) ∈ (step s r).log :=
  List.mem_append_right _ (List.mem_singleton_self _)

theorem log_length (s : State U) (r : Request U) :
    (step s r).log.length = s.log.length + 1 := by simp [log_step]

theorem step_extends (s : State U) (r : Request U) : s.hist.Extends (step s r).hist := by
  change s.hist.Extends (nextHist s (plan s r))
  cases plan s r with
  | publish a => exact s.hist.publish_extends a
  | receive x i => exact s.hist.receive_extends x i
  | _ => exact .refl _

theorem used_mono (s : State U) (r : Request U) : s.used ⊆ (step s r).used := by
  change s.used ⊆ nextUsed s (plan s r)
  cases plan s r with
  | ask _ i => exact Finset.subset_insert i _
  | _ => exact Finset.Subset.refl _

theorem rank_le (s : State U) (r : Request U) :
    (step s r).hist.rank ≤ s.hist.rank + 1 := by
  change (nextHist s (plan s r)).rank ≤ s.hist.rank + 1
  cases plan s r <;> simp [nextHist]

def readRequest (b : Bool) (u : U) (c : Nat) : Request U :=
  if b then .challenge u c else .reveal u c

def readQuery (b : Bool) (u : U) (c i : Nat) : Query U :=
  if b then .challenge u c i else .reveal u c

def Source (s : State U) (r : Request U) : Decision U → Prop
  | .deny => True
  | .create u => r = .create u [] ∧ s.owner = none
  | .publish a => permit s r = some a
  | .receive x i => ∃ u c, r = .deliver u c x ∧ delivery s u c x = some i
  | .expose x => r = .compromise x
  | .ask b i => ∃ u c, r = readRequest b u c ∧ fetch s u c = some i

theorem source (s : State U) (r : Request U) : Source s r (plan s r) := by
  cases r with
  | create u xs =>
    rw [plan]
    split
    · rename_i ok
      obtain ⟨empty, rfl⟩ := Policy.create_iff.mp ok
      exact ⟨rfl, empty⟩
    · trivial
  | compromise x => rfl
  | challenge u c =>
    rw [plan]
    cases hit : fetch s u c with
    | none => trivial
    | some => exact ⟨u, c, rfl, hit⟩
  | reveal u c =>
    rw [plan]
    cases hit : fetch s u c with
    | none => trivial
    | some => exact ⟨u, c, rfl, hit⟩
  | deliver u c x =>
    rw [plan]
    cases hit : delivery s u c x with
    | none => trivial
    | some => exact ⟨u, c, rfl, hit⟩
  | add u x =>
    change Source s _ ((permit s (.add u x)).elim .deny .publish)
    cases hit : permit s (.add u x) with
    | none => trivial
    | some => exact hit
  | remove u x =>
    change Source s _ ((permit s (.remove u x)).elim .deny .publish)
    cases hit : permit s (.remove u x) with
    | none => trivial
    | some => exact hit
  | update u =>
    change Source s _ ((permit s (.update u)).elim .deny .publish)
    cases hit : permit s (.update u) with
    | none => trivial
    | some => exact hit

theorem origin {d : Decision U} (hit : plan s r = d) : Source s r d :=
  hit ▸ source s r

theorem create_origin (hit : plan s r = .create u) : r = .create u [] ∧ s.owner = none :=
  origin hit

theorem publish_origin (hit : plan s r = .publish a) :
    ∃ creator, s.owner = some creator ∧ Roster.Permit s.hist creator r a :=
  Option.bind_eq_some_iff.mp (show permit s r = some a from origin hit)

theorem expose_iff : plan s r = .expose x ↔ r = .compromise x :=
  ⟨fun hit ↦ origin hit, fun eq ↦ eq ▸ rfl⟩

theorem index_sound (hit : s.index u c = some i) :
    i ∈ s.hist.seen ∧ (s.hist.event i).author = u := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp hit
  exact History.index_sound found

theorem fetch_iff : fetch s u c = some i ↔
    s.index u c = some i ∧
      (s.hist.event i = .join u ∨ s.hist.event i = .update u) ∧ i ∉ s.used := by
  cases own : s.owner <;> simp [State.index, fetch, own, History.readIndex_iff]

theorem read_iff : plan s (readRequest b u c) = .ask b i ↔ fetch s u c = some i := by
  cases b <;> cases h : fetch s u c <;> simp [readRequest, plan, h, Option.elim]

theorem ask_origin (hit : plan s r = .ask b i) :
    ∃ u c, r = readRequest b u c ∧ fetch s u c = some i := origin hit

theorem ask_fresh (hit : plan s r = .ask b i) : i ∉ s.used := by
  obtain ⟨_, _, _, found⟩ := ask_origin hit
  exact (fetch_iff.mp found).2.2

theorem ask_used (hit : plan s r = .ask b i) : (step s r).used = insert i s.used := by
  change nextUsed s _ = _
  rw [hit]
  rfl

theorem ask_mem (hit : plan s r = .ask b i) : i ∈ (step s r).used := by
  rw [ask_used hit]
  exact Finset.mem_insert_self ..

theorem ask_seen (hit : plan s r = .ask b i) : i ∈ s.hist.seen := by
  obtain ⟨_, _, _, found⟩ := ask_origin hit
  exact (index_sound (fetch_iff.mp found).1).1

theorem ask_log (hit : plan s r = .ask b i) :
    ∃ u c, r = readRequest b u c ∧ s.index u c = some i ∧ (s.hist.event i).row = some u ∧
      readQuery b u c i ∈ (step s r).log := by
  obtain ⟨u, c, eq, found⟩ := ask_origin hit
  obtain ⟨idx, row, _⟩ := fetch_iff.mp found
  refine ⟨u, c, eq, idx, ?_, ?_⟩
  · rcases row with row | row <;> rw [row] <;> rfl
  · have logged' := logged s r
    subst r
    cases b <;> simpa [readQuery, readRequest, entry, Request.record, op, idx] using logged'

theorem challenge_log (hit : plan s r = .ask true i) :
    ∃ u c, Query.challenge u c i ∈ (step s r).log := by
  obtain ⟨u, c, _, _, _, h⟩ := ask_log hit
  exact ⟨u, c, h⟩

theorem ask_distinct {r' : Request U} {b' : Bool}
    (early : plan s r = .ask b i) (kept : (step s r).used ⊆ t.used)
    (late : plan t r' = .ask b' j) : i ≠ j := by
  rintro rfl
  exact ask_fresh late (kept (ask_mem early))

theorem snapshot_log (hit : plan s r = .expose x) :
    Query.compromise x (s.hist.inbox x) ∈ (step s r).log := by
  rw [expose_iff.mp hit]
  exact logged _ _

theorem snapshot_origin (hit : plan s r = .expose x) (held : j ∈ D1Recovery.ids s.hist x k) :
    Query.compromise x (s.hist.inbox x) ∈ (step s r).log ∧
    j ∈ s.hist.inbox x ∧ j ∈ s.hist.seen ∧ (s.hist.event j).row = some x ∧
    ∀ sk : Nat → PPT.Word, (j, sk j) ∈ D1Recovery.store s.hist x k sk := by
  obtain ⟨mem, row⟩ := D1Recovery.id_row held
  exact ⟨snapshot_log hit, mem, s.hist.sub x mem, row,
    fun _ ↦ D1Recovery.store_mem.mpr ⟨held, rfl⟩⟩

theorem delivery_iff : delivery s u c x = some i ↔ s.index u c = some i ∧
    Policy.ready s.hist.dag s.hist.event s.hist.seen s.hist.inbox i x = true := by
  unfold delivery
  cases idx : s.index u c with
  | none => simp
  | some j =>
    by_cases eq : j = i
    · subst j
      simp [Option.filter]
    · simp [Option.filter, eq]

theorem receive_origin (hit : plan s r = .receive x i) :
    (∃ u c, r = .deliver u c x ∧ s.index u c = some i) ∧
    Policy.ready s.hist.dag s.hist.event s.hist.seen s.hist.inbox i x = true ∧
    i ∈ s.hist.seen ∧ i ∉ s.hist.inbox x ∧
    (step s r).hist = s.hist.receive x i ∧
    (step s r).hist.inbox x = s.hist.inbox x ∪ s.hist.dag.atEvent i := by
  obtain ⟨u, c, req, ok⟩ := (show ∃ u c, r = .deliver u c x ∧ delivery s u c x = some i
    from origin hit)
  obtain ⟨idx, ready⟩ := delivery_iff.mp ok
  have known := Policy.ready_mem ready
  have eq : (step s r).hist = s.hist.receive x i := by
    change nextHist s _ = _
    rw [hit]
    rfl
  exact ⟨⟨u, c, req, idx⟩, ready, known, Policy.ready_new ready, eq,
    by rw [eq, History.receive_inbox _ _ _ known]⟩

theorem owner_mono (r : Request U) (own : s.owner = some creator) :
    (step s r).owner = some creator := by
  change nextOwner s (plan s r) = _
  cases hit : plan s r with
  | create u =>
    have impossible := own.symm.trans (create_origin hit).2
    contradiction
  | _ => exact own

theorem index_mono (r : Request U) (idx : s.index u c = some i) :
    (step s r).index u c = some i := by
  obtain ⟨creator, own, found⟩ := Option.bind_eq_some_iff.mp idx
  exact Option.bind_eq_some_iff.mpr
    ⟨creator, owner_mono r own, (step_extends s r).index_stable found⟩

theorem history_publish (hit : plan s r = .publish a) :
    (step s r).hist = s.hist.publish a := by
  change nextHist s _ = _
  rw [hit]
  rfl

theorem publish_index (hit : plan s r = .publish a) :
    (step s r).index a.author (s.count a.author + 1) = some s.hist.rank := by
  obtain ⟨creator, own, _⟩ := publish_origin hit
  rw [State.index, owner_mono r own, history_publish hit, State.count, own]
  exact s.hist.index_publish_new creator a

theorem denied (hit : plan s r = .deny) :
    step s r = {s with log := s.log ++ [entry s r .deny]} := by
  rw [step, hit]
  rfl

theorem challenge_entry (s : State U) (u : U) (c : Nat) :
    Query.challenge u c ((s.index u c).getD 0) ∈ (step s (.challenge u c)).log :=
  logged _ _

theorem rejected_update (hit : plan s (.update u) = .deny) :
    Query.update u 0 ∈ (step s (.update u)).log := by
  rw [denied hit]
  exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem entry_update (s : State U) (r : Request U) (d : Decision U) (x : U) (i : Nat) :
    entry s r d = .update x i ↔ r = .update x ∧ number s d = i := by
  cases r <;> simp [entry, Request.record, op]

private theorem entry_challenge (s : State U) (r : Request U) (d : Decision U)
    (u : U) (c i : Nat) :
    entry s r d = .challenge u c i ↔ r = .challenge u c ∧ (s.index u c).getD 0 = i := by
  cases r <;> simp [entry, Request.record, op]
  grind

private theorem entry_compromise (s : State U) (r : Request U) (d : Decision U)
    (x : U) (v : View) :
    entry s r d = .compromise x v ↔ r = .compromise x ∧ s.hist.inbox x = v := by
  cases r <;> simp [entry, Request.record, observed]
  grind

theorem update_step_iff (pos : 0 < i) :
    Query.update x i ∈ (step s r).log ↔ Query.update x i ∈ s.log ∨
      ∃ a, plan s r = .publish a ∧ s.hist.rank = i ∧ a.row = some x := by
  rw [log_step, List.mem_append, List.mem_singleton, eq_comm (a := Query.update x i),
    entry_update]
  apply or_congr_right
  constructor
  · rintro ⟨rfl, eq⟩
    have form : plan s (.update x) = (permit s (.update x)).elim .deny .publish := rfl
    rw [form] at eq
    cases hit : permit s (.update x) with
    | none =>
      rw [hit] at eq
      exact False.elim (pos.ne eq)
    | some a =>
      rw [hit] at eq
      have good : plan s (.update x) = .publish a := by rw [form, hit]; rfl
      obtain ⟨_, _, ok⟩ := publish_origin good
      exact ⟨a, good, eq, Policy.update_row ok⟩
  · rintro ⟨a, hit, eq, row⟩
    obtain ⟨_, _, ok⟩ := publish_origin hit
    exact ⟨(Policy.publish_row_iff ok).mp row, by rw [hit]; exact eq⟩

private theorem history_step_iff (s : State U) (r : Request U) (x : U) (i : Nat) :
    (i ∈ (step s r).hist.seen ∧ ((step s r).hist.event i).row = some x) ↔
      (i ∈ s.hist.seen ∧ (s.hist.event i).row = some x) ∨
        ∃ a, plan s r = .publish a ∧ s.hist.rank = i ∧ a.row = some x := by
  change (i ∈ (nextHist s (plan s r)).seen ∧
    ((nextHist s (plan s r)).event i).row = some x) ↔ _
  cases plan s r with
  | publish a =>
    by_cases current : i = s.hist.rank
    · subst i
      simp [nextHist]
    · by_cases old : i ∈ s.hist.seen
      · simp [nextHist, old, Ne.symm current, (s.hist.publish_extends a).event i old]
      · simp [nextHist, old, current, Ne.symm current]
  | receive y j => simp [nextHist]
  | _ => simp [nextHist]

theorem reachable_step (ok : s.hist.Reachable) (r : Request U) : (step s r).hist.Reachable := by
  change (nextHist s (plan s r)).Reachable
  cases plan s r with
  | publish a => exact ok.send a
  | receive x i => exact ok.deliver x i
  | _ => exact ok

theorem used_step_iff :
    i ∈ (step s r).used ↔ i ∈ s.used ∨ ∃ b, plan s r = .ask b i := by
  change i ∈ nextUsed s (plan s r) ↔ _
  cases plan s r <;> simp [nextUsed, or_comm, eq_comm]

structure Valid (s : State U) : Prop where
  reachable : s.hist.Reachable
  empty : s.owner = none → s.hist.seen = ∅
  bound : s.hist.seen.card ≤ s.log.length
  used : s.used ⊆ s.hist.seen
  consumed : ∀ i ∈ s.used, (s.hist.event i).row.isSome = true
  update : ∀ x i, 0 < i → (Query.update x i ∈ s.log ↔
    i ∈ s.hist.seen ∧ (s.hist.event i).row = some x)
  challenge : ∀ u c i, 0 < i → Query.challenge u c i ∈ s.log → s.index u c = some i
  snapshot : ∀ x v, Query.compromise x v ∈ s.log →
    ∃ g : History U, g.Extends s.hist ∧ g.inbox x = v

theorem Valid.logged (ok : Valid s) : Logged s.hist.event s.hist.seen s.log :=
  ⟨s.hist.positive, fun i hi x ↦
    (ok.update x i (s.hist.positive i hi)).trans (and_iff_right hi)⟩

theorem Valid.views (ok : Valid s) {v : View} (hit : Query.compromise x v ∈ s.log) :
    v ⊆ s.hist.seen ∧ s.hist.dag.Closed v := by
  obtain ⟨g, ext, rfl⟩ := ok.snapshot x v hit
  exact ⟨(g.sub x).trans ext.seen, ext.closed (g.sub x) (g.localClosed x)⟩

theorem valid_init (anchor : U) : Valid (init anchor) where
  reachable := .start anchor
  empty _ := rfl
  bound := le_rfl
  used := Finset.empty_subset _
  consumed _ h := (Finset.notMem_empty _ h).elim
  update _ _ _ := by simp [init, History.empty]
  challenge _ _ _ _ h := by cases h
  snapshot _ _ h := by cases h

theorem valid_step (ok : Valid s) (r : Request U) : Valid (step s r) := by
  have ext := step_extends s r
  have reachable := reachable_step ok.reachable r
  refine ⟨reachable, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro own
    have prev : s.owner = none := by
      cases eq : s.owner with
      | none => rfl
      | some creator =>
        have impossible := own.symm.trans (owner_mono r eq)
        contradiction
    have empty := ok.empty prev
    change (nextHist s (plan s r)).seen = ∅
    cases hit : plan s r with
    | publish a =>
      obtain ⟨_, found, _⟩ := publish_origin hit
      rw [prev] at found
      contradiction
    | _ => exact empty
  · have growth := rank_le s r
    rw [reachable.rank_eq, ok.reachable.rank_eq] at growth
    rw [log_length]
    exact (Nat.le_of_succ_le_succ growth).trans (Nat.succ_le_succ ok.bound)
  · intro i hi
    rcases used_step_iff.mp hi with mem | ⟨_, hit⟩
    · exact ext.seen (ok.used mem)
    · exact ext.seen (ask_seen hit)
  · intro i hi
    rcases used_step_iff.mp hi with mem | ⟨_, hit⟩
    · rw [ext.event i (ok.used mem)]
      exact ok.consumed i mem
    · obtain ⟨_, _, _, _, row, _⟩ := ask_log hit
      rw [ext.event i (ask_seen hit), row]
      rfl
  · intro x i pos
    rw [update_step_iff pos, ok.update x i pos, history_step_iff]
  · intro u c i pos asked
    rw [log_step, List.mem_append, List.mem_singleton] at asked
    rcases asked with old | new
    · exact index_mono r (ok.challenge _ _ _ pos old)
    obtain ⟨_, idx⟩ := (entry_challenge _ _ _ _ _ _).mp new.symm
    apply index_mono
    cases found : s.index u c with
    | none =>
      rw [found] at idx
      exact (pos.ne idx).elim
    | some a =>
      rw [found] at idx
      exact congrArg some idx
  · intro x v comp
    rw [log_step, List.mem_append, List.mem_singleton] at comp
    rcases comp with old | new
    · obtain ⟨g, before, eq⟩ := ok.snapshot x v old
      exact ⟨g, before.trans ext, eq⟩
    · exact ⟨s.hist, ext, ((entry_compromise _ _ _ _ _).mp new.symm).2⟩

theorem Valid.step (ok : Valid s) (r : Request U) : Valid (Ledger.step s r) :=
  valid_step ok r

theorem step_logged (ok : Valid s) (r : Request U) :
    Logged (step s r).hist.event (step s r).hist.seen (step s r).log :=
  (valid_step ok r).logged

theorem check_bound (ok : Valid s) (k : Nat) :
    (Cost.check s.hist.dag k s.log).steps ≤ Cost.checkBound s.log.length s.log.length :=
  Cost.check_steps le_rfl fun _ _ h ↦ (Finset.card_le_card (ok.views h).1).trans ok.bound

structure Progress (s t : State U) : Prop where
  hist : s.hist.Extends t.hist
  owner : ∀ {u}, s.owner = some u → t.owner = some u
  used : s.used ⊆ t.used
  log : s.log.IsPrefix t.log

omit [DecidableEq U] in
theorem Progress.refl (s : State U) : Progress s s :=
  ⟨.refl s.hist, fun h ↦ h, Finset.Subset.refl _, ⟨[], List.append_nil _⟩⟩

omit [DecidableEq U] in
theorem Progress.trans (a : Progress s t) (b : Progress t f) : Progress s f :=
  ⟨a.hist.trans b.hist, fun h ↦ b.owner (a.owner h), a.used.trans b.used, a.log.trans b.log⟩

omit [DecidableEq U] in
theorem Progress.mem (a : Progress s t) (hit : q ∈ s.log) : q ∈ t.log := a.log.subset hit

theorem Progress.index (a : Progress s t) (idx : s.index u c = some i) :
    t.index u c = some i := by
  obtain ⟨_, own, found⟩ := Option.bind_eq_some_iff.mp idx
  exact Option.bind_eq_some_iff.mpr ⟨_, a.owner own, a.hist.index_stable found⟩

theorem step_progress (s : State U) (r : Request U) : Progress s (step s r) :=
  ⟨step_extends s r, fun h ↦ owner_mono r h, used_mono s r, ⟨_, rfl⟩⟩

@[simp] theorem run_nil (s : State U) : run s [] = s := rfl

@[simp] theorem run_cons (s : State U) (r : Request U) (rs : List (Request U)) :
    run s (r :: rs) = run (step s r) rs := rfl

theorem run_append (s : State U) (xs ys : List (Request U)) :
    run s (xs ++ ys) = run (run s xs) ys := List.foldl_append

theorem run_progress (s : State U) (rs : List (Request U)) : Progress s (run s rs) := by
  induction rs generalizing s with
  | nil => exact .refl _
  | cons r rs ih => exact (step_progress s r).trans (ih _)

theorem run_extends (s : State U) (rs : List (Request U)) :
    s.hist.Extends (run s rs).hist := (run_progress s rs).hist

theorem valid_run (ok : Valid s) (rs : List (Request U)) : Valid (run s rs) := by
  induction rs generalizing s with
  | nil => exact ok
  | cons r rs ih => exact ih (valid_step ok r)

theorem run_logged (anchor : U) (rs : List (Request U)) :
    let out := run (init anchor) rs
    Logged out.hist.event out.hist.seen out.log :=
  (valid_run (valid_init anchor) rs).logged

theorem run_length (s : State U) (rs : List (Request U)) :
    (run s rs).log.length = s.log.length + rs.length := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    rw [run_cons, ih, log_length, List.length_cons]
    omega

theorem run_rank (anchor : U) (rs : List (Request U)) :
    (run (init anchor) rs).hist.rank ≤ rs.length + 1 := by
  have ok := valid_run (valid_init anchor) rs
  have bound := ok.bound
  rw [run_length, show (init anchor).log.length = 0 from rfl, Nat.zero_add] at bound
  rw [ok.reachable.rank_eq]
  exact Nat.succ_le_succ bound

theorem intermediate (s : State U) (xs : List (Request U)) (r : Request U)
    (ys : List (Request U)) :
    Progress (step (run s xs) r) (run s (xs ++ r :: ys)) := by
  rw [run_append, run_cons]
  exact run_progress _ _

theorem ask_final (hit : plan s r = .ask b i) (later : Progress (step s r) f) :
    i ∈ f.used ∧ i ∈ f.hist.seen ∧ ∃ u c, r = readRequest b u c ∧
      f.index u c = some i ∧ (f.hist.event i).row = some u ∧
      readQuery b u c i ∈ f.log ∧ fetch f u c = none := by
  obtain ⟨u, c, req, idx, row, log⟩ := ask_log hit
  have ext := (step_progress s r).trans later
  have known := ask_seen hit
  have mem := later.used (ask_mem hit)
  have stable := ext.index idx
  refine ⟨mem, ext.hist.seen known, u, c, req, stable, ?_, later.mem log, ?_⟩
  · rw [ext.hist.event i known, row]
  · cases result : fetch f u c with
    | none => rfl
    | some j =>
      obtain ⟨found, _, fresh⟩ := fetch_iff.mp result
      obtain rfl := Option.some.inj (found.symm.trans stable)
      exact (fresh mem).elim

theorem ask_once (hit : plan s r = .ask b i) (later : Progress (step s r) f) :
    ∃ u c, r = readRequest b u c ∧ f.index u c = some i ∧
      plan f (.challenge u c) = .deny ∧ plan f (.reveal u c) = .deny := by
  obtain ⟨_, _, u, c, req, found, _, _, miss⟩ := ask_final hit later
  exact ⟨u, c, req, found, by rw [plan, miss]; rfl, by rw [plan, miss]; rfl⟩

theorem snapshot_final (hit : plan s r = .expose x) (later : Progress (step s r) f)
    (held : j ∈ D1Recovery.ids s.hist x k) :
    Query.compromise x (s.hist.inbox x) ∈ f.log ∧
    f.hist.dag.Closed (s.hist.inbox x) ∧ s.hist.inbox x ⊆ f.hist.seen ∧
    j ∈ (Retention.last k).keep (rows f.hist.event (s.hist.inbox x) x) ∧
    (f.hist.event j).row = some x ∧
    ∀ sk : Nat → PPT.Word, (j, sk j) ∈ D1Recovery.store s.hist x k sk := by
  have ext := ((step_progress s r).trans later).hist
  obtain ⟨log, _, known, row, key⟩ := snapshot_origin hit held
  refine ⟨later.mem log, ext.closed (s.hist.sub x) (s.hist.localClosed x),
    (s.hist.sub x).trans ext.seen, ?_, ?_, key⟩
  · rw [ext.rows_eq (s.hist.sub x)]
    exact held
  · rw [ext.event j known, row]

theorem immediate (ok : Valid s) (hit : plan s r = .publish a) :
    fetch (step s r) a.author (s.count a.author + 1) =
      if a.row.isSome then some s.hist.rank else none := by
  obtain ⟨creator, own, _⟩ := publish_origin hit
  have used : (step s r).used = s.used := by
    change nextUsed s _ = _
    rw [hit]
    rfl
  rw [fetch, owner_mono r own, used, history_publish hit, State.count, own]
  exact s.hist.readIndex_publish_new creator a ok.used

def Issued (f : State U) : Prop :=
  ∀ i ∈ f.hist.seen, ∃ (s : State U) (r : Request U) (a : Event U),
    plan s r = .publish a ∧ s.hist.rank = i ∧ Progress (step s r) f

theorem issued_init (anchor : U) : Issued (init anchor) :=
  fun i hi ↦ (Finset.notMem_empty i hi).elim

theorem issued_step (old : Issued s) (r : Request U) : Issued (step s r) := by
  intro i hi
  by_cases known : i ∈ s.hist.seen
  · obtain ⟨t, u, a, hit, eq, prev⟩ := old i known
    exact ⟨t, u, a, hit, eq, prev.trans (step_progress s r)⟩
  change i ∈ (nextHist s (plan s r)).seen at hi
  cases hit : plan s r with
  | publish a =>
    rw [hit, nextHist, History.publish_seen] at hi
    exact ⟨s, r, a, hit, ((Finset.mem_insert.mp hi).resolve_right known).symm, .refl _⟩
  | _ =>
    rw [hit] at hi
    exact (known hi).elim

theorem issued_run (anchor : U) (rs : List (Request U)) : Issued (run (init anchor) rs) := by
  suffices ∀ t : State U, Issued t → Issued (run t rs) from this _ (issued_init anchor)
  induction rs with
  | nil => exact fun _ h ↦ h
  | cons r rs ih => exact fun _ h ↦ ih _ (issued_step h r)

theorem Issued.author (made : Issued f) (hi : i ∈ f.hist.seen) :
    Active f.hist.dag f.hist.event (f.hist.dag.atEvent i) (f.hist.event i).author := by
  obtain ⟨s, r, a, hit, rfl, later⟩ := made i hi
  obtain ⟨_, _, ok⟩ := publish_origin hit
  have ext := later.hist
  rw [history_publish hit] at ext
  have known : s.hist.rank ∈ (s.hist.publish a).seen := Finset.mem_insert_self ..
  rw [ext.active_event known, ext.event _ known, History.publish_event]
  exact Roster.author_active ok

theorem Issued.nonempty (made : Issued f) (hi : i ∈ f.hist.seen) :
    (Roster.roster f.hist (f.hist.dag.atEvent i)).Nonempty :=
  ⟨_, Roster.mem_event.mpr ⟨_, made.author hi, rfl⟩⟩

variable {α : Type} {tag : Nat ↪ α} {n : Nat}
  {layout : BeeKEMVariants.Dynamic.Heap.Layout α}
  {rr rx : Request U}

theorem snapshot_excludes (ok : Valid f) (made : Issued f) (safe : check f k = true)
    (ask : plan s rr = .ask true i) (queried : Progress (step s rr) f)
    (comp : plan t rx = .expose x) (observedAt : Progress (step t rx) f)
    (held : j ∈ D1Recovery.ids t.hist x k)
    (fit : Roster.Fits tag (Roster.roster f.hist (f.hist.dag.atEvent i)) n layout)
    (sk : Nat → PPT.Word) : ¬ (layout 1).dep (tag j) := by
  have known := ((step_progress s rr).trans queried).hist.seen (ask_seen ask)
  have pos : 0 < n := fit.count ▸ Finset.card_pos.mpr (made.nonempty known)
  obtain ⟨u, c, challenge⟩ := challenge_log ask
  obtain ⟨recorded, _, _, _, key⟩ := snapshot_origin comp held
  exact D1Recovery.snapshot_excludes (.refl f.hist)
    ((step_progress t rx).trans observedAt).hist known fit pos ok.logged
    ((check_iff f k).mp safe) (queried.mem challenge) (observedAt.mem recorded) (key sk)

theorem published_excludes {base : State U} {rp : Request U}
    (ok : Valid f) (safe : check f k = true)
    (pub : plan base rp = .publish a) (published : Progress (step base rp) f)
    (ask : plan s rr = .ask true base.hist.rank) (queried : Progress (step s rr) f)
    (comp : plan t rx = .expose x) (observedAt : Progress (step t rx) f)
    (held : j ∈ D1Recovery.ids t.hist x k)
    (fit : Roster.Fits tag (Roster.after base.hist a) n layout)
    (sk : Nat → PPT.Word) : ¬ (layout 1).dep (tag j) := by
  obtain ⟨_, _, allow⟩ := publish_origin pub
  have old := published.hist
  rw [history_publish pub] at old
  have known : base.hist.rank ∈ (base.hist.publish a).seen := Finset.mem_insert_self ..
  have pos : 0 < n := fit.count ▸ Finset.card_pos.mpr (Roster.after_nonempty allow)
  obtain ⟨u, c, challenge⟩ := challenge_log ask
  obtain ⟨recorded, _, _, _, key⟩ := snapshot_origin comp held
  exact D1Recovery.snapshot_excludes old ((step_progress t rx).trans observedAt).hist
    known fit pos ok.logged ((check_iff f k).mp safe) (queried.mem challenge)
    (observedAt.mem recorded) (key sk)

theorem answer_record {S R : Type} {ans : Answer S R}
    (numbered : ans.op = op s r (plan s r))
    (seen : ans.seen = observed s r (plan s r)) :
    (step s r).log = s.log ++ [r.record ans] := by
  rw [log_step]
  cases r <;> simp [entry, Request.record, numbered, seen]

theorem challenge_count_step (s : State U) (r : Request U) :
    challengeCount (step s r).log = challengeCount s.log + r.cost := by
  rw [log_step]
  cases r <;> simp [challengeCount, List.countP_append, entry, Request.record,
    Request.cost, Query.isChallenge]

theorem challenge_count_run (s : State U) (rs : List (Request U)) :
    challengeCount (run s rs).log = challengeCount s.log + (rs.map Request.cost).sum := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    rw [run_cons, ih, challenge_count_step, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem wallet_step (s : State U) (r : Request U) (x : U) (k : Nat)
    {sk sk' : Nat → PPT.Word} (same : ∀ j ∈ D1Recovery.ids s.hist x k, sk j = sk' j) :
    D1Recovery.store (step s r).hist x k sk' =
      match plan s r with
      | .publish a =>
        if a.row = some x then
          (Retention.last k).registerKey (D1Recovery.store s.hist x k sk)
            (s.hist.rank, sk' s.hist.rank)
        else D1Recovery.store s.hist x k sk
      | _ => D1Recovery.store s.hist x k sk := by
  rw [D1Recovery.store_congr same]
  change D1Recovery.store (nextHist s (plan s r)) x k sk' = _
  cases plan s r with
  | publish a => exact D1Recovery.store_publish _ _ _ _ _
  | receive y i => exact D1Recovery.store_receive _ _ _ _ _ _
  | _ => rfl

section Adaptive

variable {Ω S R : Type} (G : Game U Ω S R) (view : S → State U) (k : Nat) (ω : Ω)
  (align : ∀ st r b, let ans := G.call k ω st r (if r.cost = 0 then none else some b)
    view ans.state = step (view st) r ∧
    (view ans.state).log = (view st).log ++ [r.record ans])

include align

theorem execute (w : Nat → Bool) (j : Nat) (st : S) (a : Strategy U R) :
    let f := view (G.finish k ω w j st a)
    ∃ rs, f = run (view st) rs ∧ f.log = (view st).log ++ (G.execute k ω w j st a).log := by
  induction a generalizing j st with
  | stop _ => exact ⟨[], rfl, (List.append_nil _).symm⟩
  | ask r next ih =>
    let ans := G.call k ω st r (if r.cost = 0 then none else some (w j))
    obtain ⟨xs, state, log⟩ := ih ans.reply (j+r.cost) ans.state
    have ok := align st r (w j)
    change view ans.state = _ ∧ (view ans.state).log = _ at ok
    refine ⟨r :: xs, ?_, ?_⟩
    · rw [run_cons, ← ok.1]
      exact state
    · rw [ok.2, List.append_assoc] at log
      exact log

theorem finalState (anchor : U) (boot : view (G.init k ω).1 = init anchor)
    (graph : ∀ st, G.graph st = (view st).hist.dag)
    (A : Game.Player U R) (w : Nat → Bool) :
    let f := view (G.finalState A k w ω)
    let transcript := G.run A k w ω
    Valid f ∧ Issued f ∧ f.log = transcript.log ∧
      (check f k = true ↔ BeePred transcript.dag k transcript.log) := by
  obtain ⟨rs, state, log⟩ := execute G view k ω align w 0 (G.init k ω).1 (A (G.init k ω).2)
  rw [boot] at state log
  have exactLog : (view (G.finalState A k w ω)).log = (G.run A k w ω).log := log
  change view (G.finalState A k w ω) = _ at state
  refine ⟨state.symm ▸ valid_run (valid_init anchor) rs, state.symm ▸ issued_run anchor rs,
    exactLog, ?_⟩
  rw [check_iff, exactLog, ← G.finalState_graph, graph]

end Adaptive

end Proofs.BeeKEM.Variants.C1.Ledger
