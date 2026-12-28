module

public import Proofs.BeeKEMVariants.D1.Transport.FanTrace

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} [LinearOrder U] {y : U} {s : Ledger.State U}
  {i : ℕ} {r : Request U} {rs : List (Request U)}

def directed : Event U → Option U
  | .grant _ x | .remove _ x => some x
  | _ => none

def ordinary (s : Ledger.State U) (i : ℕ) (y : U) :=
  Policy.active s.hist.dag s.hist.event (joined s.hist (s.hist.inbox y) i) y &&
    decide (s.hist.dag.past i ⊆ s.hist.inbox y)

def normal (s : Ledger.State U) (i : ℕ) : List (Request U) → List U
  | [] => []
  | r :: rs =>
    let rest := normal (Ledger.step s r) i rs
    match Ledger.plan s r with
    | .receive x j => if j = i ∧ ordinary s i x then x :: rest else rest
    | _ => rest

def audience (g : History U) (i : ℕ) := Roster.members g (g.dag.atEvent i)

def cross (s : Ledger.State U) (i : ℕ) (rs : List (Request U)) :=
  (normal s i rs).toFinset \ audience (Ledger.run s rs).hist i

theorem exception (sent : Ledger.plan s r = .receive y i) :
    ordinary s i y ∨ directed (s.hist.event i) = some y := by
  have gate := (Ledger.receive_origin sent).2.1
  simp only [Policy.ready, Bool.and_eq_true, Bool.or_eq_true] at gate
  rcases gate.2 with main | ⟨_, act | ⟨removed, _⟩⟩
  · exact .inl (by rw [ordinary, Bool.and_eq_true]; exact main)
  · have eq := (Policy.live_iff.mp act).grant
    rw [eq]
    exact .inr rfl
  · obtain ⟨u, eq⟩ := Policy.removed_iff.mp removed.1
    rw [eq]
    exact .inr rfl

theorem normal_later (r : Request U) (mem : y ∈ normal (Ledger.step s r) i rs) :
    y ∈ normal s i (r :: rs) := by
  rw [normal]
  dsimp only
  cases Ledger.plan s r with
  | receive x j =>
    dsimp only
    by_cases eq : j = i ∧ ordinary s i x
    · rw [ite_eq_left eq]
      exact List.mem_cons_of_mem _ mem
    · rw [ite_eq_right eq]
      exact mem
  | _ => exact mem

theorem classify (mem : y ∈ sites s i rs) :
    let e := (Ledger.run s rs).hist.event i
    y = e.author ∨ y ∈ normal s i rs ∨ directed e = some y := by
  induction rs generalizing s with
  | nil => simp [sites] at mem
  | cons r rs ih =>
    rw [sites, List.mem_append] at mem
    rw [Ledger.run_cons]
    rcases mem with head | tail
    · unfold once at head
      cases sent : Ledger.plan s r with
      | publish e =>
        simp [sent] at head
        obtain ⟨rfl, rfl⟩ := head
        have old : (s.hist.publish e).Extends (Ledger.run (Ledger.step s r) rs).hist := by
          rw [← Ledger.history_publish sent]
          exact Ledger.run_extends _ _
        have known : s.hist.rank ∈ (s.hist.publish e).seen := Finset.mem_insert_self ..
        exact .inl (by rw [old.event _ known, History.publish_event])
      | receive x j =>
        simp [sent] at head
        obtain ⟨rfl, rfl⟩ := head
        rcases exception sent with main | target
        · exact .inr (.inl (by simp [normal, sent, main]))
        · have prior := Ledger.run_extends s (r :: rs)
          have known := (Ledger.receive_origin sent).2.2.1
          have eq := prior.event _ known
          rw [Ledger.run_cons] at eq
          exact .inr (.inr (by rw [eq, target]))
      | _ => simp [sent] at head
    · rcases ih tail with who | main | target
      · exact .inl who
      · exact .inr (.inl (normal_later r main))
      · exact .inr (.inr target)

theorem budget (auth : Trace.Issued (Ledger.run s rs).hist) (i : ℕ) :
    let h := (Ledger.run s rs).hist
    (sites s i rs).length ≤ (audience h i).card + (cross s i rs).card +
      (directed (h.event i)).toFinset.card := by
  let h := (Ledger.run s rs).hist
  have sub : (sites s i rs).toFinset ⊆
      (audience h i ∪ cross s i rs) ∪ (directed (h.event i)).toFinset := by
    intro x mem
    have hit := List.mem_toFinset.mp mem
    by_cases act : x ∈ audience h i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ act)
    rcases classify hit with who | main | target
    · have known := h.sub x (sites_new hit).2
      have active : (h.event i).author ∈ audience h i :=
        Roster.mem_members.mpr (auth i known)
      exact (act (who ▸ active)).elim
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr main, act⟩))
    · exact Finset.mem_union_right _ (Option.mem_toFinset.mpr target)
  rw [← List.toFinset_card_of_nodup (sites_nodup ..)]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem update [Fintype U] (sign : Sign U Sig) (anchor : U) (i : ℕ)
    (rs : List (Request U)) {x : U}
    (row : ((Ledger.run (Ledger.init anchor) rs).hist.event i).row = some x) :
    let g := (Ledger.run (Ledger.init anchor) rs).hist
    let n := (audience g i).card
    let extra := (cross (Ledger.init anchor) i rs).card
    (sites (Ledger.init anchor) i rs).length ≤ n + extra ∧
      ∑ y, archived i (Trace.endpoint sign y anchor rs).files ≤ n + extra := by
  have auth := (Trace.tracked sign anchor anchor rs).issued
  have bound := budget auth i
  dsimp only at bound
  cases eq : (Ledger.run (Ledger.init anchor) rs).hist.event i <;>
    simp [eq, Event.row, directed] at row bound
  all_goals exact ⟨bound, (all_direct sign anchor i rs).trans bound⟩

end Proofs.BeeKEM.Variants.C1.Head.Fan
