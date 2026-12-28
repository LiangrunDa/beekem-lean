module

public import Proofs.BeeKEM.Security.LiveAdaptiveReadd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat}

def requests (a : U) (r : Nat) := steps a r ++ [Request.compromise a]

def tail (a b : U) (r : Nat) (judge : Round.Judge U P n) : Wave.Tail U P n :=
  fun hs ↦ .ask (.remove b a) fun rem ↦
    .ask (.add b a) fun rep ↦
      match rep with
      | .inl (.published c msg) => .ask (.deliver b c a) fun ack ↦
        perform (fun ys ↦ .stop (judge ys)) (requests a r)
          (hs ++ [rem, .inl (.published c msg), ack])
      | _ => .stop (judge (hs ++ [rem, rep]))

def rules (a b : U) (r : Nat) (judge : Round.Judge U P n) : Rules U P n :=
  ⟨fun _ _ _ ↦ true, tail a b r judge⟩

theorem sub (c : U → Nat) (e : Nat) (prior : List (Response U P n)) (us : List U)
    (later : List (Response U P n)) :
    inspect (fun _ _ _ ↦ true) c e prior us later ⊆ records c e us := by
  induction us generalizing e prior later with
  | nil => cases later with
    | nil => exact List.Subset.refl _
    | cons _ xs => cases xs <;> exact List.nil_subset _
  | cons u us ih =>
    rcases later with _ | ⟨ack, _ | ⟨key, rest⟩⟩
    · exact List.nil_subset _
    · exact List.nil_subset _
    · exact List.cons_subset_cons _ (List.cons_subset_cons _
        (ih (e+1) (prior ++ [ack, key]) rest))

theorem permission {a b : U} {v : Status U} (r : Nat) (judge : Round.Judge U P n)
    (hs : List (Response U P n)) (yes : v.eligible a) (old : ¬ v.updated a) :
    Follows v (tail a b r judge hs) := by
  refine ⟨trivial, fun rem ↦ ⟨trivial, ?_⟩⟩
  rintro (rep | _)
  · cases rep with
    | published c msg =>
      refine ⟨trivial, fun ack ↦ ?_⟩
      have simple : ∀ req ∈ requests a r, Simple [a] req := by
        intro req mem
        rcases List.mem_append.mp mem with before | after
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp before
          trivial
        · obtain rfl := List.mem_singleton.mp after
          exact List.mem_cons_self
      apply (Only.perform simple _ _).follows
      intro x member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨yes, fun _ ↦ old⟩
    | _ => trivial
  · trivial

variable [DecidableEq U] {a b : U} {xs : List U} (p : Nat) (watch : Watch)
    (r : Nat) (judge : Round.Judge U P n) (good : (a :: b :: xs).Nodup)

include good

theorem observable : Observable a b xs p watch (rules a b r judge) := by
  intro hs
  let us := a :: b :: xs
  let e := target p xs.length
  let c := counter a e
  let v := status a b xs p watch (rules a b r judge) hs
  apply permission r judge hs (show v.eligible a from List.mem_cons_self)
  let qs := records c e us
  have batch : Individual.Batch a b xs p qs :=
    ⟨List.forall₂_same.mpr (fun _ _ ↦ .same _)⟩
  have incline : ∀ q ∈ Individual.head a b xs p watch
      (inspect (fun _ _ _ ↦ true) c e (hs.take ((setup a b p watch xs).length+1)) us
        (hs.drop ((setup a b p watch xs).length+1))),
      Individual.Item a b xs p watch q := by
    intro q mem
    apply batch.classify good
    rcases List.mem_append.mp mem with front | rest
    · exact List.mem_append_left _ front
    rcases List.mem_append.mp rest with batchMem | relay
    · exact List.mem_append_right _ (List.mem_append_left _ (sub _ _ _ _ _ batchMem))
    · exact List.mem_append_right _ (List.mem_append_right _ relay)
  rintro ⟨u, count, i, j, hc, hu, after⟩
  have low := (List.mem_zipIdx (incline (.challenge u count i) hc)).1
  rcases List.mem_append.mp hu with first | rest
  · have bound := initial_rows first
    unfold target at low
    omega
  rcases List.mem_append.mp rest with sent | relay
  · have step : Query.update a j ∈ qs := sub _ _ _ _ _ sent
    obtain ⟨⟨x,l⟩, hit, one⟩ := List.mem_flatMap.mp step
    simp [receipt] at one
    obtain ⟨rfl, rfl⟩ := one
    rw [List.zipIdx_cons, List.mem_cons] at hit
    rcases hit with eq | member
    · have same := (Prod.mk.inj eq).2
      unfold e at same
      omega
    · have inside : a ∈ b :: xs := by simpa using List.mem_map_of_mem (f := Prod.fst) member
      exact (List.nodup_cons.mp good).1 inside
  · obtain ⟨_, _, sent⟩ := List.mem_flatMap.mp relay
    obtain ⟨_, _, eq⟩ := List.mem_map.mp sent
    contradiction

theorem covered : Covered a b xs (Continuation.player a b xs p watch (rules a b r judge)) :=
  one _ _ _ _ _ (observable p watch r judge good)

omit good [DecidableEq U] in
theorem within (hs : List (Response U P n)) :
    (tail a b r judge hs).Within (r+4) := by
  intro rem
  rintro (reply | _)
  · cases reply with
    | published c msg =>
      intro ack
      have limited := perform_within (tail := fun ys ↦ .stop (judge ys)) (q := 0)
        (fun _ ↦ True.intro) (requests a r)
        (hs ++ [rem, .inl (.published c msg), ack])
      simp only [Nat.zero_add, requests, List.length_append, steps,
        List.length_replicate, List.length_singleton] at limited
      exact limited
    | _ => trivial
  · trivial

omit good in
theorem bound :
    Game.QueryBound (Continuation.player a b xs p watch (rules a b r judge))
      (r + 4 + (initial a b xs p watch).length) :=
  Continuation.bound _ _ _ _ _ _ (within r judge)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Readd
