module

public import Proofs.BeeKEMVariants.Common.Recovery

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Policy

open Security

variable {U : Type} [DecidableEq U]

def joined (x : U) : Event U → Bool
  | .join y => decide (x = y)
  | _ => false

def removed (x : U) : Event U → Bool
  | .remove _ y => decide (x = y)
  | _ => false

def invited (x : U) : Event U → Bool
  | .grant _ y => decide (x = y)
  | _ => false

theorem joined_iff {x : U} {a : Event U} :
    joined x a = true ↔ a = .join x := by
  cases a <;> simp [joined, eq_comm]

theorem removed_iff {x : U} {a : Event U} :
    removed x a = true ↔ ∃ y, a = .remove y x := by
  cases a <;> simp [removed, eq_comm]

theorem invited_iff {x : U} {a : Event U} :
    invited x a = true ↔ a = .grant a.author x := by
  cases a <;> simp [invited, Event.author, eq_comm]

def member (d : DAG) (v : Nat → Event U) (s : View) (x : U) : Bool :=
  if _hs : s.Nonempty then
    (member d v (d.prior s) x ||
      decide (∃ i ∈ d.batch s, joined x (v i) = true)) &&
    !(decide (∃ i ∈ d.batch s, removed x (v i) = true))
  else false
termination_by s.card
decreasing_by exact Finset.card_lt_card (d.prior_lt _hs)

def active (d : DAG) (v : Nat → Event U) (s : View) (x : U) : Bool :=
  member (structuralDAG d v) v (structuralView v s) x

variable {d : DAG} {v : Nat → Event U} {s seen : View} {x a creator : U}
    {inbox : U → View} {i j : Nat} {r : Request U} {e : Event U}

theorem member_iff : member d v s x = true ↔ Member d v s x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · rw [member, Member, dite_eq_left hs, dite_eq_left hs]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, joined_iff, removed_iff, ih _ (d.prior_lt hs)]
    · rw [member, Member, dite_eq_right hs, dite_eq_right hs]
      simp

theorem active_iff : active d v s x = true ↔ Active d v s x :=
  member_iff

theorem inactive_iff : active d v s x = false ↔ ¬ Active d v s x := by
  rw [← active_iff]
  simp

def create (owner : Option U) (_a : U) (xs : List U) : Bool :=
  decide (owner = none ∧ xs = [])

omit [DecidableEq U] in
theorem create_iff {owner : Option U} {xs : List U} :
    create owner a xs = true ↔ owner = none ∧ xs = [] := by
  simp [create]

def fresh (d : DAG) (v : Nat → Event U) (s : View) (x : U) (i : Nat) : Bool :=
  decide (∀ j ∈ s,
    (joined x (v j) = true ∨ removed x (v j) = true ∨ removed (v i).author (v j) = true) →
      j ∈ d.past i)

def live (d : DAG) (v : Nat → Event U) (s : View) (x : U) (i : Nat) : Bool :=
  decide (i ∈ s) && invited x (v i) && decide ((v i).author ≠ x) &&
    active d v (d.past i) (v i).author && !active d v (d.past i) x &&
    active d v s (v i).author && !active d v s x && fresh d v s x i

def pending (d : DAG) (v : Nat → Event U) (s : View) (x : U) : Bool :=
  decide (∃ i ∈ s, live d v s x i = true)

def revocable (d : DAG) (v : Nat → Event U) (s : View) (a x : U) : Bool :=
  decide (∃ i ∈ s, live d v s x i = true ∧ (v i).author = a)

def author (creator : U) : Request U → U
  | .add a _ | .remove a _ | .update a => a
  | _ => creator

def canGrant (d : DAG) (v : Nat → Event U) (s : View) (a x : U) : Bool :=
  active d v s a && !active d v s x && decide (a ≠ x)

def canRemove (d : DAG) (v : Nat → Event U) (s : View) (a x : U) : Bool :=
  active d v s a && (active d v s x || revocable d v s a x) && decide (a ≠ x)

def publish (d : DAG) (v : Nat → Event U) (seen : View) (inbox : U → View)
    (creator : U) : Request U → Option (Event U)
  | .add a x => if canGrant d v (inbox a) a x then some (.grant a x) else none
  | .remove a x => if canRemove d v (inbox a) a x then some (.remove a x) else none
  | .update x =>
    if active d v (inbox x) x then some (.update x)
    else if decide (seen = ∅ ∧ creator = x) || pending d v (inbox x) x then some (.join x)
    else none
  | _ => none

def paid (d : DAG) (v : Nat → Event U) (s : View) (x : U) (i : Nat) : Bool :=
  decide (∀ j ∈ d.past i, active d v (d.atEvent j) x = true → j ∈ s)

def ready (d : DAG) (v : Nat → Event U) (seen : View) (inbox : U → View)
    (i : Nat) (x : U) : Bool :=
  let s := inbox x
  let t := s ∪ d.atEvent i
  decide (i ∈ seen ∧ i ∉ s) &&
    ((active d v t x && decide (d.past i ⊆ s)) ||
      (paid d v s x i && (live d v t x i ||
        (removed x (v i) && pending d v s x && !active d v t x))))

theorem ready_mem (h : ready d v seen inbox i x = true) : i ∈ seen := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem ready_new (h : ready d v seen inbox i x = true) : i ∉ inbox x := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem publish_author (h : publish d v seen inbox creator r = some e) :
    e.author = author creator r := by
  cases r <;> simp only [publish, author] at h ⊢ <;> try contradiction
  all_goals split_ifs at h <;> cases h <;> rfl

theorem publish_row_iff (h : publish d v seen inbox creator r = some e) :
    e.row = some x ↔ r = .update x := by
  cases r <;> simp only [publish] at h <;> try contradiction
  all_goals split_ifs at h <;> cases h <;> simp [Event.row]

omit [DecidableEq U] in
private theorem test_iff {p : Bool} {c z : Event U} :
    (if p then some c else none) = some z ↔ p = true ∧ c = z := by
  cases p <;> simp

theorem grant_iff : publish d v seen inbox creator (.add a x) = some e ↔
    Active d v (inbox a) a ∧ ¬ Active d v (inbox a) x ∧ a ≠ x ∧ e = .grant a x := by
  rw [publish, test_iff, eq_comm (a := e)]
  simp [canGrant, active_iff, inactive_iff, and_assoc]

theorem remove_iff : publish d v seen inbox creator (.remove a x) = some e ↔
    Active d v (inbox a) a ∧
    (Active d v (inbox a) x ∨ revocable d v (inbox a) a x = true) ∧
      a ≠ x ∧ e = .remove a x := by
  rw [publish, test_iff, eq_comm (a := e)]
  simp [canRemove, active_iff, and_assoc]

theorem update_iff : publish d v seen inbox creator (.update x) = some (.update x) ↔
    Active d v (inbox x) x := by
  rw [publish]
  split_ifs <;> simp_all [active_iff]

theorem join_iff : publish d v seen inbox creator (.update x) = some (.join x) ↔
    ¬ Active d v (inbox x) x ∧ (seen = ∅ ∧ creator = x ∨ pending d v (inbox x) x = true) := by
  rw [publish]
  split_ifs <;> simp_all [active_iff]

theorem update_row (h : publish d v seen inbox creator (.update x) = some e) :
    e.row = some x :=
  (publish_row_iff h).mpr rfl

structure Authorization (d : DAG) (v : Nat → Event U) (s : View) (x : U) (i : Nat) :
    Prop where
  known : i ∈ s
  grant : v i = .grant (v i).author x
  other : (v i).author ≠ x
  issued : Active d v (d.past i) (v i).author
  eligible : ¬ Active d v (d.past i) x
  sponsor : Active d v s (v i).author
  waiting : ¬ Active d v s x
  newer : ∀ j ∈ s, (v j = .join x ∨ (∃ y, v j = .remove y x) ∨
    (∃ y, v j = .remove y (v i).author)) → j ∈ d.past i

theorem live_iff : live d v s x i = true ↔ Authorization d v s x i := by
  simp only [live, fresh, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, invited_iff,
    active_iff, inactive_iff, joined_iff, removed_iff, and_assoc]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,l⟩
    exact ⟨a,b,c,e,f,g,h,l⟩
  · rintro ⟨a,b,c,e,f,g,h,l⟩
    exact ⟨a,b,c,e,f,g,h,l⟩

theorem pending_iff : pending d v s x = true ↔ ∃ i, Authorization d v s x i := by
  simp only [pending, decide_eq_true_eq, live_iff]
  exact ⟨fun ⟨i,_,a⟩ ↦ ⟨i,a⟩,fun ⟨i,a⟩ ↦ ⟨i,a.known,a⟩⟩

theorem revocable_iff : revocable d v s a x = true ↔
    ∃ i, Authorization d v s x i ∧ (v i).author = a := by
  simp only [revocable, decide_eq_true_eq, live_iff]
  exact ⟨fun ⟨i,_,b,c⟩ ↦ ⟨i,b,c⟩,fun ⟨i,b,c⟩ ↦ ⟨i,b.known,b,c⟩⟩

theorem join_authorized (hs : seen.Nonempty) :
    publish d v seen inbox creator (.update x) = some (.join x) ↔
      ∃ i, Authorization d v (inbox x) x i := by
  simp only [join_iff, pending_iff, hs.ne_empty, false_and, false_or]
  exact ⟨And.right,fun h ↦ ⟨by obtain ⟨_,g⟩ := h; exact g.waiting,h⟩⟩

theorem can_revoke (h : Authorization d v (inbox a) x i) (ha : (v i).author = a) :
    publish d v seen inbox creator (.remove a x) = some (.remove a x) := by
  subst a
  exact remove_iff.mpr ⟨h.sponsor,Or.inr (revocable_iff.mpr ⟨i,h,rfl⟩),h.other,rfl⟩

omit [DecidableEq U] in

theorem after_change (h : Authorization d v s x i) (hj : j ∈ s)
    (changed : v j = .join x ∨ ∃ y, v j = .remove y x) : j ∈ d.past i :=
  h.newer _ hj (changed.imp_right Or.inl)

theorem no_reuse (hj : j ∈ s) (changed : v j = .join x ∨ ∃ y, v j = .remove y x)
    (old : j ∉ d.past i) : live d v s x i = false := by
  apply Bool.eq_false_iff.mpr
  intro use
  exact old (after_change (live_iff.mp use) hj changed)

theorem spent (hj : j ∈ s) (changed : v j = .join x ∨ ∃ y, v j = .remove y x)
    (head : ∀ i ∈ s, j ∉ d.past i) : pending d v s x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,use⟩ := pending_iff.mp h
  exact head i use.known (after_change use hj changed)

theorem spent_at (changed : v j = .join x ∨ ∃ y, v j = .remove y x) :
    pending d v (d.atEvent j) x = false :=
  spent (Finset.mem_insert_self _ _) changed
    (fun _ hi p ↦ d.not_past j (before_of_before_at p hi))

theorem join_requires_new_grant (hs : seen.Nonempty) (hj : j ∈ inbox x)
    (changed : v j = .join x ∨ ∃ y, v j = .remove y x)
    (ok : publish d v seen inbox creator (.update x) = some (.join x)) :
    ∃ i ∈ inbox x, v i = .grant (v i).author x ∧ j ∈ d.past i := by
  obtain ⟨i,grant⟩ := (join_authorized hs).mp ok
  exact ⟨i,grant.known,grant.grant,after_change grant hj changed⟩

end Proofs.BeeKEM.Variants.C1.Policy
