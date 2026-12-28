module

public import Proofs.BeeKEM.Security.LiveRejoinRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

variable {U : Type}

variable {a b u : U} {xs : List U} {p l r j e : Nat} {sa sb : View}
    {watch : Watch} {q : Query U}

theorem cycles_only (hit : q ∈ cyclesLog a b e l) :
    ∃ j < l, q = .remove a b (e+2*j) ∨ q = .add a b (e+2*j+1) ∨
      q = .deliver a (e+2*j+2) b := by
  induction l with
  | zero => contradiction
  | succ l ih =>
    rw [cyclesLog, List.mem_append] at hit
    rcases hit with old | last
    · obtain ⟨j, lt, form⟩ := ih old
      exact ⟨j, by omega, form⟩
    · exact ⟨l, Nat.lt_succ_self _, by simpa [cycleLog] using last⟩

theorem cycle_seen (lt : j < l) :
    let i := target p xs.length + 2*j
    Query.remove a b i ∈ log a b xs p l r watch sa sb ∧
    Query.add a b (i+1) ∈ log a b xs p l r watch sa sb ∧
    Query.deliver a (i+2) b ∈ log a b xs p l r watch sa sb := by
  obtain ⟨ra, rb, rd⟩ := cycle_mem a b (target p xs.length) lt
  simp [log, phaseLog, ra, rb, rd]

theorem first_entries (good : (a :: b :: xs).Nodup) {q : Query U}
    (mem : q ∈ phaseLog a b xs p l watch) : Entries a b p (index p xs.length l) watch sa sb q := by
  simp only [phaseLog, List.mem_append] at mem
  rcases mem with ((prefixMem | swapMem) | pairMem) | sent
  · have ok := early good q prefixMem
    cases q <;> simp only [Early, Entries] at ok ⊢ <;>
      first | exact .inl ok | exact ⟨ok.1, ok.2.trans_le (Nat.le_add_right _ _)⟩
  · have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    obtain ⟨j, lt, choice⟩ := cycles_only swapMem
    rcases choice with rfl | rfl | rfl
    · trivial
    · exact ⟨ne, by unfold index; omega⟩
    · trivial
  · simp only [pairLog, receipt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at pairMem
    rcases pairMem with (rfl | rfl) | (rfl | rfl) <;> simp [Entries]
  · rcases List.mem_append.mp sent with left | right
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
      trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
      trivial

theorem entries (good : (a :: b :: xs).Nodup) {q : Query U}
    (mem : q ∈ log a b xs p l r watch sa sb) : Entries a b p (index p xs.length l) watch sa sb q := by
  simp only [log, List.mem_append] at mem
  rcases mem with ((before | left) | right) | comp
  · exact first_entries good before
  · obtain ⟨_, _, rfl⟩ := turns_only _ _ _ left
    exact .inl rfl
  · obtain ⟨_, le, rfl⟩ := turns_only _ _ _ right
    exact .inr (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at comp
    rcases comp with rfl | rfl <;> simp [Entries]

theorem base_mem (mem : q ∈ baseLog a b p watch) :
    q ∈ log a b xs p l r watch sa sb := by
  have seen : q ∈ setupLog a b p watch xs := by
    induction xs with
    | nil => exact mem
    | cons x xs ih => exact List.mem_append_left _ ih
  simp [log, phaseLog, seen]

theorem early_mem (pos : 0 < j) (le : j ≤ p+1) :
    Query.update a j ∈ log a b xs p l r watch sa sb ∧
    (observe p watch j = true → Query.compromise a (earlyView j) ∈ log a b xs p l r watch sa sb) := by
  have ok := warm_mem a (observe p watch) pos le
  exact ⟨base_mem (List.mem_append_left _ (List.mem_append_left _ ok.1)),
    fun h ↦ base_mem (List.mem_append_left _ (List.mem_append_left _ (ok.2 h)))⟩

theorem before_repair :
    Query.compromise a (earlyView (p+1)) ∈ log a b xs p l r watch sa sb :=
  (early_mem (Nat.succ_pos p) le_rfl).2 (by simp [observe])

theorem recovered : Query.update a (p+3) ∈ log a b xs p l r watch sa sb :=
  base_mem (by simp [baseLog, sentLog])

theorem aTurns (a b : U) (xs : List U) (lt : j < r) :
    Query.update a (index p xs.length l+2+j) ∈ log a b xs p l r watch sa sb :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (turns_mem _ _ lt)))

theorem bTurns (a b : U) (xs : List U) (lt : j < r) :
    Query.update b (index p xs.length l+2+r+j) ∈ log a b xs p l r watch sa sb :=
  List.mem_append_left _ (List.mem_append_right _ (turns_mem _ _ lt))

theorem challengeA (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.challenge a (index p xs.length l+1) (index p xs.length l) ∈ log a b xs p l r watch sa sb := by
  simp [log, phaseLog, pairLog, receipt]

theorem challengeB (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.challenge b 1 (index p xs.length l+1) ∈ log a b xs p l r watch sa sb := by
  simp [log, phaseLog, pairLog, receipt]

theorem compromised (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.compromise a sa ∈ log a b xs p l r watch sa sb ∧
    Query.compromise b sb ∈ log a b xs p l r watch sa sb := by simp [log]

theorem challenged :
    Query.update a (index p xs.length l) ∈ log a b xs p l r watch sa sb ∧
    Query.update b (index p xs.length l+1) ∈ log a b xs p l r watch sa sb := by
  simp [log, phaseLog, pairLog, receipt]

theorem gap_row (u : U) : Query.update u (p+2) ∉ log a b xs p l r watch sa sb := by
  intro rot
  simp only [log, phaseLog, List.mem_append] at rot
  rcases rot with (((((setup | swap) | pair) | delivery) | left) | right) | comp
  · have := initial_rows setup
    omega
  · obtain ⟨_, _, bad⟩ := cycles_only swap
    rcases bad with h | h | h <;> contradiction
  · simp [pairLog, receipt, index, target] at pair
    omega
  · rcases List.mem_append.mp delivery with h | h <;>
      obtain ⟨_, _, bad⟩ := List.mem_map.mp h <;> contradiction
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ left
    have := (Query.update.inj eq).2
    unfold index target at le
    omega
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ right
    have := (Query.update.inj eq).2
    unfold index target at le
    omega
  · simp at comp

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
