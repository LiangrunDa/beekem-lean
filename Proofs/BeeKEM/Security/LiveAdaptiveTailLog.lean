module

public import Proofs.BeeKEM.Security.LiveAdaptiveTail

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {a b u : U} {xs : List U} {p i : Nat} {watch : Watch} {ys : List (Query U)}

def head (a b : U) (xs : List U) (p : Nat) (watch : Watch) (ys : List (Query U))
    [DecidableEq U] :=
  let us := a :: b :: xs
  let e := target p xs.length
  setupLog a b p watch xs ++ (ys ++ relayLog us (counter a e) (us.zipIdx e))

def Seen (us : List U) (e : Nat) (s : View) : Prop :=
  ∀ u i, (u,i) ∈ us.zipIdx e → i ∈ s

def Later (us : List U) (e : Nat) : Query U → Prop
  | .challenge .. | .add .. => False
  | .update _ i => i = 0 ∨ e + us.length ≤ i
  | .compromise _ s => Seen us e s
  | _ => True

def Item (a b : U) (xs : List U) (p : Nat) (watch : Watch) : Query U → Prop
  | .add _ y i => y ≠ a ∧ i < target p xs.length
  | .update y i =>
    (y = a ∧ (i ≤ p+1 ∨ i = p+3)) ∨
      (y,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) ∨
      i = 0 ∨ target p xs.length + (a :: b :: xs).length ≤ i
  | .challenge y _ i => (y,i) ∈ (a :: b :: xs).zipIdx (target p xs.length)
  | .compromise y s => Previous a p watch y s ∨ Seen (a :: b :: xs) (target p xs.length) s
  | _ => True

structure Valid (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (tr : Transcript U) : Prop where
  classify : ∀ q ∈ tr.log, Item a b xs p watch q
  recovery : Query.update a (p+3) ∈ tr.log
  past : ∀ u i, (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) →
    p + 3 ∈ tr.dag.past i

variable [DecidableEq U]

def Batch (a b : U) (xs : List U) (p : Nat) (ys : List (Query U)) : Prop :=
  Changes (fun _ ↦ false)
    (records (counter a (target p xs.length)) (target p xs.length) (a :: b :: xs)) ys

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length

theorem Batch.changes (h : Batch a b xs p ys) (watch : Watch) : Changes (fun _ ↦ false)
    (head a b xs p watch (records (counter a e) e (us))) (head a b xs p watch ys) := by
  have base (qs : List (Query U)) : List.Forall₂ (Edit (fun _ ↦ false)) qs qs :=
    List.forall₂_same.mpr (fun _ _ ↦ .same _)
  exact ⟨List.rel_append (base _) (List.rel_append h.edits (base _))⟩

theorem Batch.classify (h : Batch a b xs p ys) (good : (us).Nodup)
    {q : Query U} (mem : q ∈ head a b xs p watch ys) : Item a b xs p watch q := by
  have back : ∃ z ∈ head a b xs p watch (records (counter a e) e (us)),
      Edit (fun _ ↦ false) z q := by
    have proof := (h.changes watch).edits
    clear h
    generalize head a b xs p watch (records (counter a e) e (us)) = src at *
    generalize head a b xs p watch ys = dst at *
    induction proof with
    | nil => contradiction
    | cons first _ ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨_, List.mem_cons_self, first⟩
      obtain ⟨_, hit, ok⟩ := ih tail
      exact ⟨_, List.mem_cons_of_mem _ hit, ok⟩
  obtain ⟨_, before, edit⟩ := back
  cases edit with
  | opened => trivial
  | same =>
    rcases List.mem_append.mp before with left | right
    · have ok := early good _ left
      cases q with
      | add => exact ok
      | update => exact .inl ⟨ok, initial_rows left⟩
      | compromise => exact .inl ok
      | _ => simp only [Early, Item] at ok ⊢
    rcases List.mem_append.mp right with batch | relay
    · obtain ⟨⟨u,i⟩, hit, one⟩ := List.mem_flatMap.mp batch
      simp only [receipt, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact .inr (.inl hit)
      · exact hit
    · obtain ⟨_, _, sent⟩ := List.mem_flatMap.mp relay
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp sent
      trivial

theorem Batch.recovered (h : Batch a b xs p ys) (watch : Watch) :
    Query.update a (p+3) ∈ head a b xs p watch ys := by
  apply (h.changes watch).update.mpr
  have base : Query.update a (p+3) ∈ setupLog a b p watch xs := by
    clear h
    induction xs with
    | nil => simp [setupLog, baseLog, sentLog]
    | cons x xs ih => exact List.mem_append_left _ ih
  exact List.mem_append_left _ base

theorem Batch.initial (h : Batch a b xs p ys) (watch : Watch) :
    Query.compromise a (earlyView (p+1)) ∈ head a b xs p watch ys := by
  apply (h.changes watch).exposed.mpr
  have base : Query.compromise a (earlyView (p+1)) ∈ setupLog a b p watch xs := by
    clear h
    induction xs with
    | nil =>
      exact List.mem_append_left _ (List.mem_append_left _
        ((warm_mem a (observe p watch) (Nat.succ_pos p) le_rfl).2 (by simp [observe])))
    | cons x xs ih => exact List.mem_append_left _ ih
  exact List.mem_append_left _ base

theorem Batch.compromised (h : Batch a b xs p ys) (good : (us).Nodup)
    {s : View} (mem : Query.compromise u s ∈ head a b xs p watch ys) : Previous a p watch u s := by
  have old := (h.changes watch).exposed.mp mem
  rcases List.mem_append.mp old with left | right
  · exact early good _ left
  rcases List.mem_append.mp right with batch | relay
  · obtain ⟨⟨_,_⟩, _, one⟩ := List.mem_flatMap.mp batch
    simp [receipt] at one
  · obtain ⟨_, _, sent⟩ := List.mem_flatMap.mp relay
    obtain ⟨_, _, eq⟩ := List.mem_map.mp sent
    contradiction

theorem Batch.event (h : Batch a b xs p ys) (watch : Watch) (hit : (u,i) ∈ (us).zipIdx e) :
    Query.update u i ∈ head a b xs p watch ys := by
  apply (h.changes watch).update.mpr
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨(u,i), hit, List.mem_cons_self⟩))

theorem Batch.valid (h : Batch a b xs p ys) (good : (us).Nodup)
    {tr : Transcript U} {tail : List (Query U)}
    (log : tr.log = head a b xs p watch ys ++ tail)
    (later : ∀ q ∈ tail, Later (us) e q)
    (past : ∀ u i, (u,i) ∈ (us).zipIdx e → p + 3 ∈ tr.dag.past i) :
    Valid a b xs p watch tr := by
  refine ⟨?_, log.symm ▸ List.mem_append_left tail (h.recovered watch), past⟩
  intro q mem
  rw [log, List.mem_append] at mem
  rcases mem with left | right
  · exact h.classify good left
  · have ok := later q right
    cases q with
    | update => exact .inr (.inr ok)
    | compromise => exact .inr ok
    | _ => simp only [Later, Item] at ok ⊢

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
