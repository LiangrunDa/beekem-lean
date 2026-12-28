module

public import Proofs.BeeKEM.Security.LiveIntervalGap
public import Proofs.BeeKEM.Security.LiveIntervalReadout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave Wide Wide.Select

variable {U : Type} {P : Suite}

variable {a b u : U} {xs : List U} {p l r j : Nat} {watch : Watch} {sa sb : View}

theorem warm_bound (rot : Query.update u j ∈ warmLog a watch l) : j ≤ l := by
  induction l with
  | zero => simp [warmLog] at rot
  | succ l ih =>
    rw [warmLog, List.mem_append, List.mem_append] at rot
    rcases rot with (earlier | now) | last
    · exact (ih earlier).trans (Nat.le_succ _)
    · simp only [List.mem_singleton, Query.update.injEq] at now
      exact now.2.le
    · split at last <;> simp at last

theorem initial_rows (rot : Query.update u j ∈ setupLog a b p watch xs) :
    j ≤ p+1 ∨ j = p+3 := by
  induction xs with
  | nil =>
    rw [setupLog, baseLog, List.mem_append, List.mem_append] at rot
    rcases rot with (warm | add) | sent
    · exact .inl (warm_bound warm)
    · simp [addedLog, deliveries] at add
    · simp [sentLog, deliveries] at sent
      exact .inr sent.2
  | cons x xs ih =>
    rw [setupLog, List.mem_append] at rot
    apply ih
    apply rot.resolve_right
    intro add
    rcases List.mem_cons.mp add with bad | sent
    · contradiction
    obtain ⟨_, _, bad⟩ := List.mem_map.mp sent
    contradiction

theorem gap_row (u : U) : Query.update u (p+2) ∉ log a b xs p r watch sa sb := by
  intro rot
  simp only [log, phaseLog, List.mem_append] at rot
  rcases rot with ((((setup | pair) | delivery) | left) | right) | comp
  · have := initial_rows setup
    omega
  · simp [pairLog, receipt, target] at pair
    omega
  · rcases List.mem_append.mp delivery with h | h <;>
      obtain ⟨_, _, bad⟩ := List.mem_map.mp h <;> contradiction
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ left
    have := (Query.update.inj eq).2
    unfold target at le
    omega
  · obtain ⟨_, le, eq⟩ := turns_only _ _ _ right
    have := (Query.update.inj eq).2
    unfold target at le
    omega
  · simp at comp

theorem Reached.two {m q : Nat} {a b x y : User m} {xs : List (User m)}
    {i : Wide.Slot q} {t : Transcript (User m)}
    (h : Reached a b xs p r watch t.dag t.log)
    (which : i.val+1 = target p xs.length ∨ i.val+1 = target p xs.length + 1)
    (role : a = x ∨ a = y) :
    (Interval.Offsets.either x y (xs.length+1)).AllowsGap i t := by
  obtain ⟨lo, val, ready⟩ := h.interval which
  apply Interval.Offsets.either_allows ready role
  · unfold target at which
    omega
  · obtain ⟨_, _, eq, _⟩ := h.shape
    rw [val, eq]
    exact gap_row

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
