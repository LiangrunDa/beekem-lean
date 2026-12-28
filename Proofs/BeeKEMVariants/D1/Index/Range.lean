module

public import Proofs.BeeKEMVariants.D1.Index.RangeBatch
public import Proofs.BeeKEMVariants.D1.Index.RangeThreshold

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range

namespace Program

open Expr Index

structure Resident (s : Index) : Prop where
  built : Built s
  finite : Stored s
  values : Memory s s.n
  pack : ∀ w, Capacity s.n w → ∃ image : Packed s.n w, image.decode = s

theorem resident {s : Index} (h : Built s) : Resident s :=
  ⟨h, stored h, (stored h).memory h (Nat.le_refl _),
    fun _ cap ↦ ⟨encode h cap, decode_encode h cap⟩⟩

theorem initial : Resident empty ∧ empty.n = 0 := ⟨resident .init, rfl⟩

structure Update (s : Index) (x : Nat) : Prop where
  result : append.run s x = s.push x
  state : Resident (append.run s x)
  length : (append.run s x).n = s.n + 1
  steps : append.steps s x ≤ 478
  memory : Memory s (s.n + 1)
  safe : append.Safe s x (s.n + 1)
  writes : (append.edits s x).length ≤ 7
  edits : applyEdits (flat s) (append.edits s x) = flat (append.run s x)
  bounds : ∀ w, Capacity (s.n + 1) w → EditsFit (s.n + 1) w (append.edits s x)

theorem update {s : Index} {x : Nat} (h : Built s) (past : x ≤ s.n) : Update s x := by
  obtain ⟨p, valid⟩ := h.valid
  have safe := append_safe valid past
  have mem := (stored h).memory h (Nat.le_succ _)
  refine ⟨append_eq _ _, ?_, ?_, append_cost _ _, mem, safe, append.edits_length _ _,
    run_edits _ _ _, ?_⟩
  · rw [append_eq]
    exact resident (h.push past)
  · rw [append_eq, push_n]
  · intro w cap
    exact safe.edits_fit mem cap ((show x ≤ bound (s.n + 1) by unfold bound; omega).trans_lt cap.data)

structure Lookup (s : Index) (t : Nat) : Prop where
  result : eval s t probe = s.ask t
  steps : probe.steps s t ≤ 322
  safe : probe.Safe s t s.n
  state : Resident s
  words : ∀ w, Capacity s.n w → t < 2^w →
    ∀ a : Expr .word, Visit s t probe a → eval s t a < 2^w

theorem lookup {s : Index} (h : Built s) (t : Nat) : Lookup s t := by
  obtain ⟨p, valid⟩ := h.valid
  have safe := probe_safe valid t
  exact ⟨probe_eq _ _, probe_cost _ _, safe, resident h,
    fun _ cap fit _ path ↦ path.word (resident h).values cap fit safe⟩

def applyEvent (s : Index) (real : Bool) (x : Nat) : Index :=
  if real then append.run s x else s

def eventSteps (s : Index) (real : Bool) (x : Nat) : Nat :=
  if real then 1 + append.steps s x else 1

theorem event_cost (s : Index) (real : Bool) (x : Nat) : eventSteps s real x ≤ 479 := by
  have := append_cost s x
  unfold eventSteps
  split <;> omega

end Program

namespace Index

open Program Boundary Threshold

variable {U : Type} {d : DAG} {v : Nat → Event U} {w : View} {s : Index}
  {i : Nat} {g : History U} {x creator : U} {a : Event U}

theorem Represents.online (rep : Represents d v w s) (closed : d.Closed w)
    (fresh : i ∉ w) (ready : d.past i ⊆ w) :
    let real := (v i).structural
    let past := size v (d.past i)
    let next := applyEvent s real past
    Represents d v (insert i w) next ∧ Resident next ∧
    eventSteps s real past ≤ 479 ∧
    (real = true → Update s past) ∧ (real = false → next = s) := by
  dsimp only
  have rep' : Represents d v (insert i w)
      (applyEvent s (v i).structural (size v (d.past i))) := by
    rw [applyEvent, append_eq]
    exact rep.step closed fresh ready
  refine ⟨rep', resident rep'.built, event_cost _ _ _,
    fun _ ↦ update rep.built (rep.past_le ready), ?_⟩
  intro grant
  simp only [applyEvent, grant, Bool.false_eq_true, ite_false]

theorem Represents.probe_stack (rep : Represents d v w s) (t : Nat) :
    Lookup s t ∧ (Expr.eval s t probe = true ↔ t ∈ stack d v w) :=
  ⟨lookup rep.built t, by rw [probe_eq, rep.cuts]⟩

def replay (d : DAG) (v : Nat → Event U) (zs : List Nat) : Index :=
  zs.foldl (fun a j ↦ applyEvent a (v j).structural (size v (d.past j))) empty

theorem replay_valid (v : Nat → Event U) {zs : List Nat}
    (top : Topo d w zs) (closed : d.Closed w) :
    Represents d v w (replay d v zs) := by
  induction zs using List.reverseRecOn generalizing w with
  | nil =>
    rw [← top.listed]
    exact represents_empty _ _
  | append_singleton zs j ih =>
    have eq : w = insert j zs.toFinset := by rw [← top.listed]; simp
    have old : Topo d zs.toFinset zs :=
      ⟨rfl, (List.nodup_append.mp top.nodup).1, (List.pairwise_append.mp top.order).1⟩
    have closed' : d.Closed zs.toFinset := by
      simpa only [List.take_left] using top.closed_take closed zs.length
    have fresh : j ∉ zs.toFinset := by
      intro mem
      exact (List.nodup_append.mp top.nodup).2.2 j (List.mem_toFinset.mp mem) j (by simp) rfl
    have ready : d.past j ⊆ zs.toFinset := by
      intro z hz
      have inside := closed j (by rw [eq]; exact Finset.mem_insert_self _ _) hz
      rw [eq, Finset.mem_insert] at inside
      exact inside.resolve_left (d.ranked hz).ne
    rw [eq, replay, List.foldl_append]
    exact ((ih old closed').online closed' fresh ready).1

theorem replay_spec (v : Nat → Event U) {zs : List Nat}
    (top : Topo d w zs) (closed : d.Closed w) (t : Nat) :
    let s := replay d v zs
    s.n = size v w ∧ Lookup s t ∧
    (Expr.eval s t probe = true ↔ t ∈ stack d v w) := by
  have rep := replay_valid v top closed
  exact ⟨rep.count, rep.probe_stack t⟩

variable [DecidableEq U]

theorem Represents.tau_size {p : View} (rep : Represents d v w s) (sub : p ⊆ w) :
    tau d v p x ≤ s.n := by
  rw [rep.count]
  exact (tau_le _ _ _ _).trans (Finset.card_le_card (Finset.filter_subset_filter _ sub))

theorem Represents.tau_words {p : View} {bits : Nat}
    (rep : Represents d v w s) (sub : p ⊆ w) (cap : Capacity s.n bits) :
    let t := tau d v p x
    t < 2^bits ∧ ∀ a : Expr .word, Expr.Visit s t probe a → Expr.eval s t a < 2^bits := by
  have size := rep.tau_size (x := x) sub
  have fit := (size.trans (show s.n ≤ bound s.n by unfold bound; omega)).trans_lt cap.data
  exact ⟨fit, (lookup rep.built _).words _ cap fit⟩

theorem Represents.probe_arrival (rep : Represents g.dag g.event w s)
    (allow : Roster.Permit g creator (.update x) a)
    (sub : w ⊆ g.seen) (hc : g.dag.Closed w) (ready : g.inbox x ⊆ w) :
    let next := g.publish a
    let past := g.inbox x
    let t := tau g.dag g.event past x
    Lookup s t ∧
    (Active next.dag next.event (insert g.rank w) x ↔
      if Policy.joined x a then
        (removals g.event w x).card = (removals g.event past x).card ∧
          Expr.eval s t probe = true
      else Active g.dag g.event w x ∧ tau g.dag g.event w x ≤ size g.event past) := by
  dsimp only
  rw [probe_eq]
  exact ⟨lookup rep.built _, rep.update_arrival allow sub hc ready⟩

end Index
end Proofs.BeeKEM.Variants.C1.Range
