module

public import Proofs.BeeKEM.Security.LiveAdaptiveRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {lock : U → Bool} {qs ys : List (Query U)} {g : DAG}
    {a x : U} {c i j k : Nat} {s : View}

structure Changes (lock : U → Bool) (qs ys : List (Query U)) : Prop where
  edits : List.Forall₂ (Edit lock) qs ys

namespace Changes

variable (h : Changes lock qs ys)
include h

theorem transfer {Q : Query U → Prop} {R : Query U → Prop}
    (step : ∀ z w, Edit lock z w → Q z → R w) (hit : ∃ z ∈ qs, Q z) : ∃ w ∈ ys, R w := by
  obtain ⟨edits⟩ := h
  induction edits with
  | nil => simp at hit
  | cons edit _ ih =>
    obtain ⟨q, mem, hq⟩ := hit
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_, List.mem_cons_self, step _ _ edit hq⟩
    obtain ⟨w, hw, ans⟩ := ih ⟨q, tail, hq⟩
    exact ⟨w, List.mem_cons_of_mem _ hw, ans⟩

theorem consistent {Q : Query U → Prop} (agree : ∀ z w, Edit lock z w → (Q z ↔ Q w)) :
    (∃ w ∈ ys, Q w) ↔ ∃ z ∈ qs, Q z := by
  obtain ⟨edits⟩ := h
  induction edits with
  | nil => rfl
  | cons edit _ ih => simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ih, agree _ _ edit]

theorem same {q : Query U} (ok : ∀ u c i, q ≠ .challenge u c i ∧ q ≠ .reveal u c) :
    q ∈ ys ↔ q ∈ qs := by
  have eq := h.consistent (Q := fun z ↦ q = z) (by
    intro z w step
    cases step with
    | same => rfl
    | opened u c i _ => exact iff_of_false (ok u c i).1 (ok u c i).2)
  simpa using eq

theorem update : Query.update a i ∈ ys ↔ Query.update a i ∈ qs :=
  h.same (by simp)

theorem added : Query.add x a i ∈ ys ↔ Query.add x a i ∈ qs :=
  h.same (by simp)

theorem exposed : Query.compromise a s ∈ ys ↔ Query.compromise a s ∈ qs :=
  h.same (by simp)

theorem delivered : Query.deliver a c x ∈ ys ↔ Query.deliver a c x ∈ qs :=
  h.same (by simp)

theorem original (ask : Query.challenge a c i ∈ ys) : Query.challenge a c i ∈ qs := by
  obtain ⟨edits⟩ := h
  induction edits with
  | nil => contradiction
  | cons edit _ ih =>
    rcases List.mem_cons.mp ask with eq | mem
    · cases edit with
      | same => exact List.mem_cons.mpr (.inl eq)
      | opened => contradiction
    · exact List.mem_cons_of_mem _ (ih mem)

theorem reading (ask : Query.challenge a c i ∈ qs) :
    Query.challenge a c i ∈ ys ∨ lock a = false ∧ Query.reveal a c ∈ ys := by
  have outcome := h.transfer (Q := fun q ↦ q = .challenge a c i)
    (R := fun z ↦ z = .challenge a c i ∨ lock a = false ∧ z = .reveal a c)
    (by
      intro z w step eq
      cases step with
      | same => exact .inl eq
      | opened u n e ok =>
        obtain ⟨rfl, rfl, rfl⟩ := Query.challenge.inj eq
        exact .inr ⟨ok, rfl⟩) ⟨_, ask, rfl⟩
  obtain ⟨z, hz, rfl | ⟨no, rfl⟩⟩ := outcome
  · exact .inl hz
  · exact .inr ⟨no, hz⟩

theorem locked (yes : lock a = true) (ask : Query.challenge a c i ∈ qs) :
    Query.challenge a c i ∈ ys :=
  (h.reading ask).resolve_right fun contra ↦ Bool.false_ne_true (contra.1.symm.trans yes)

theorem identity : IsUpdate ys i ↔ IsUpdate qs i := by
  exact exists_congr fun _ ↦ h.update

theorem ctou_eq : ctou g ys s = ctou g qs s := by
  ext o
  simp only [ctou, Set.mem_ofPred_eq, LatestAt, h.identity]

theorem safe (ok : BeePred g k qs) : BeePred g k ys := by
  intro u n e ask x seen leak o ho
  rw [h.ctou_eq] at ho
  rcases ok _ _ _ (h.original ask) _ _ (h.exposed.mp leak) _ ho with fsu | pcs | cfs
  · obtain ⟨p, f, chain, early, late⟩ := fsu
    exact .inl ⟨p, f, ⟨fun j ↦ h.update.mpr (chain.present j), chain.ordered⟩, early, late⟩
  · obtain ⟨i, rot, before, after⟩ := pcs
    exact .inr (.inl ⟨i, h.update.mpr rot, before, after⟩)
  · obtain ⟨p, f, chain, late, left, right⟩ := cfs
    exact .inr (.inr ⟨p, f, ⟨fun j ↦ h.update.mpr (chain.present j), chain.ordered⟩,
      late, left, right⟩)

end Changes

open Wide Wide.Select

namespace Changes

variable {m q L : Nat} {lock : User m → Bool} {t w : Transcript (User m)}
    {xs zs : List (Query (User m))} {a : User m} {lo i : Wide.Slot q}
    {T : Interval.Offsets m L}

theorem recovery (h : Changes lock xs zs) (ok : Interval.Recovery g xs lo i a) :
    Interval.Recovery g zs lo i a := by
  refine ⟨ok.ordered, h.update.mpr ok.rotated, ?_, ?_, ?_, ?_⟩
  · exact fun j lt x up ↦ ok.earlier j lt x (h.update.mp up)
  · exact fun j l r x up ↦ ok.sent j l r x (h.update.mp up)
  · exact fun j l r x up ne p seen b add ↦
      ok.joins j l r x (h.update.mp up) ne p seen b (h.added.mp add)
  · intro b s leak
    rcases ok.snapshots b s (h.exposed.mp leak) with delivered | ⟨who, earlier⟩
    · exact .inl ⟨delivered.1, fun x u v hu hv add up ↦
        delivered.2 x u v hu hv (h.added.mp add) (h.update.mp up)⟩
    · exact .inr ⟨who, fun j seen up ↦ earlier j seen (h.update.mp up)⟩

theorem allows (h : Changes lock t.log w.log) (same : w.dag = t.dag)
    (ok : T.AllowsGap i t) : T.AllowsGap i w := by
  obtain ⟨j, s, ready, gap⟩ := ok
  refine ⟨j, s, ?_, gap.le, fun u left right x up ↦
    gap.silent u left right x (h.update.mp up)⟩
  rw [same]
  exact h.recovery ready

end Changes

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
