module

public import Proofs.BeeKEM.Security.LiveIntervalRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

variable {U : Type}

variable {a b x : U} {xs : List U} {sa sb : View} {p j l e r : Nat}
    {watch : Watch} {q : Query U}

def Previous (a : U) (p : Nat) (watch : Watch) (u : U) (s : View) : Prop :=
  u = a ∧ ∃ j, 0 < j ∧ j ≤ p+1 ∧ observe p watch j = true ∧ s = earlyView j

def Early (a : U) (p e : Nat) (watch : Watch) : Query U → Prop
  | .add _ u d => u ≠ a ∧ d < e
  | .update u _ => u = a
  | .challenge .. => False
  | .compromise u s => Previous a p watch u s
  | _ => True

def Entries (a b : U) (p e : Nat) (watch : Watch) (sa sb : View) : Query U → Prop
  | .add _ u d => u ≠ a ∧ d < e
  | .update u d => u = a ∨ e ≤ d
  | .challenge _ _ d => d = e ∨ d = e+1
  | .compromise u s => Previous a p watch u s ∨ (u = a ∧ s = sa) ∨ (u = b ∧ s = sb)
  | _ => True

theorem warm_entries (bound : l ≤ p+1) (mem : q ∈ warmLog a (observe p watch) l) :
    Early a p e watch q := by
  induction l with
  | zero => simp [warmLog] at mem; subst q; trivial
  | succ l ih =>
    rw [warmLog, List.mem_append, List.mem_append] at mem
    rcases mem with (prior | fresh) | last
    · exact ih (by omega) prior
    · simp at fresh
      subst q
      rfl
    · split at last
      · rename_i exposed
        simp at last
        subst q
        exact ⟨rfl, l+1, Nat.succ_pos _, bound, exposed, rfl⟩
      · contradiction

theorem early (good : (a :: b :: xs).Nodup) :
    ∀ q ∈ setupLog a b p watch xs, Early a p (target p xs.length) watch q := by
  induction xs with
  | nil =>
    have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    intro q hq
    rw [setupLog, baseLog, List.mem_append, List.mem_append] at hq
    rcases hq with (old | add) | sent
    · exact warm_entries le_rfl old
    · simp [addedLog, deliveries] at add
      rcases add with rfl | rfl
      · exact ⟨ne, by simp [target]⟩
      · trivial
    · simp [sentLog, deliveries] at sent
      rcases sent with rfl | rfl <;> simp [Early]
  | cons x xs ih =>
    have previous : (a :: b :: xs).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at good ⊢
      exact ⟨⟨good.1.1, good.1.2.2⟩, good.2.1.2, good.2.2.2⟩
    have ne : x ≠ a := fun eq ↦ (List.nodup_cons.mp good).1 (by simp [eq])
    intro q hq
    rw [setupLog, List.mem_append] at hq
    rcases hq with old | new
    · have ok := ih previous q old
      cases q <;> simp only [Early, List.length_cons, target, Nat.add_succ] at ok ⊢ <;> first | exact ok | exact ⟨ok.1, Nat.lt_succ_of_lt ok.2⟩
    · rcases List.mem_cons.mp new with rfl | sent
      · exact ⟨ne, by simp [target]⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
        trivial

theorem first_entries (good : (a :: b :: xs).Nodup) {q : Query U}
    (mem : q ∈ phaseLog a b xs p watch) : Entries a b p (target p xs.length) watch sa sb q := by
  simp only [phaseLog, List.mem_append] at mem
  rcases mem with (prefixMem | pairMem) | sent
  · have ok := early good q prefixMem
    cases q <;> simp only [Early, Entries] at ok ⊢ <;> first | exact ok | exact .inl ok
  · simp only [pairLog, receipt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at pairMem
    rcases pairMem with (rfl | rfl) | (rfl | rfl) <;> simp [Entries]
  · rcases List.mem_append.mp sent with left | right
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
      trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
      trivial

theorem entries (good : (a :: b :: xs).Nodup) {q : Query U}
    (mem : q ∈ log a b xs p r watch sa sb) : Entries a b p (target p xs.length) watch sa sb q := by
  simp only [log, List.mem_append] at mem
  rcases mem with ((before | left) | right) | comp
  · exact first_entries good before
  · obtain ⟨_, _, rfl⟩ := turns_only _ _ _ left
    exact .inl rfl
  · obtain ⟨_, le, rfl⟩ := turns_only _ _ _ right
    exact .inr (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at comp
    rcases comp with rfl | rfl <;> simp [Entries]

theorem warm_mem (a : U) (watch : Watch) (pos : 0 < j) (le : j ≤ l) :
    Query.update a j ∈ warmLog a watch l ∧
    (watch j = true → Query.compromise a (earlyView j) ∈ warmLog a watch l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [warmLog]
    by_cases last : j = l+1
    · subst j
      exact ⟨by simp, fun hit ↦ by simp [hit]⟩
    · obtain ⟨sent, snap⟩ := ih (by omega)
      exact ⟨List.mem_append_left _ (List.mem_append_left _ sent),
        fun h ↦ List.mem_append_left _ (List.mem_append_left _ (snap h))⟩

theorem base_mem (mem : q ∈ baseLog a b p watch) :
    q ∈ log a b xs p r watch sa sb := by
  have seen : q ∈ setupLog a b p watch xs := by
    induction xs with
    | nil => exact mem
    | cons x xs ih => exact List.mem_append_left _ ih
  simp [log, phaseLog, seen]

theorem early_mem (pos : 0 < j) (le : j ≤ p+1) :
    Query.update a j ∈ log a b xs p r watch sa sb ∧
    (observe p watch j = true → Query.compromise a (earlyView j) ∈ log a b xs p r watch sa sb) := by
  have ok := warm_mem a (observe p watch) pos le
  exact ⟨base_mem (List.mem_append_left _ (List.mem_append_left _ ok.1)),
    fun h ↦ base_mem (List.mem_append_left _ (List.mem_append_left _ (ok.2 h)))⟩

theorem before_repair :
    Query.compromise a (earlyView (p+1)) ∈ log a b xs p r watch sa sb :=
  (early_mem (Nat.succ_pos p) le_rfl).2 (by simp [observe])

theorem recovered : Query.update a (p+3) ∈ log a b xs p r watch sa sb :=
  base_mem (by simp [baseLog, sentLog])

theorem aTurns (a b : U) (xs : List U) (lt : j < r) :
    Query.update a (target p xs.length+2+j) ∈ log a b xs p r watch sa sb :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (turns_mem _ _ lt)))

theorem bTurns (a b : U) (xs : List U) (lt : j < r) :
    Query.update b (target p xs.length+2+r+j) ∈ log a b xs p r watch sa sb :=
  List.mem_append_left _ (List.mem_append_right _ (turns_mem _ _ lt))

theorem challengeA (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.challenge a (target p xs.length+1) (target p xs.length) ∈ log a b xs p r watch sa sb := by
  simp [log, phaseLog, pairLog, receipt]

theorem challengeB (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.challenge b 1 (target p xs.length+1) ∈ log a b xs p r watch sa sb := by
  simp [log, phaseLog, pairLog, receipt]

theorem compromised (a b : U) (xs : List U) (r : Nat) (sa sb : View) :
    Query.compromise a sa ∈ log a b xs p r watch sa sb ∧
    Query.compromise b sb ∈ log a b xs p r watch sa sb := by simp [log]

theorem challenged :
    Query.update a (target p xs.length) ∈ log a b xs p r watch sa sb ∧
    Query.update b (target p xs.length+1) ∈ log a b xs p r watch sa sb := by
  simp [log, phaseLog, pairLog, receipt]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
