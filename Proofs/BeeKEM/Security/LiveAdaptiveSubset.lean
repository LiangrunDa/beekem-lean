module

public import Proofs.BeeKEM.Security.LiveAdaptiveCohort

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n h : Nat} {us : List U} {v : Status U}

def Simple (us : List U) : Request U → Prop
  | .challenge .. | .add .. => False
  | .compromise x => x ∈ us
  | _ => True

def Only (us : List U) : Strategy U (Response U P n) → Prop
  | .stop _ => True
  | .ask r go => Simple us r ∧ ∀ y, Only us (go y)

theorem Simple.permits {r : Request U} (ok : Simple us r) (can : ∀ x ∈ us, v.eligible x) :
    v.permits r := by
  cases r with
  | compromise => exact can _ ok
  | challenge => exact ok
  | _ => trivial

theorem Simple.next {r : Request U} (ok : Simple us r) (can : ∀ x ∈ us, v.eligible x)
    (reply : Response U P n) : ∀ x ∈ us, (v.observe r reply).eligible x := by
  cases r with
  | add => exact False.elim ok
  | update =>
    rcases reply with ordinary | secret
    · cases ordinary <;> exact can
    · exact can
  | _ => exact can

theorem Only.follows {A : Strategy U (Response U P n)} (ok : Only us A)
    (can : ∀ x ∈ us, v.eligible x) : Follows v A := by
  induction A generalizing v with
  | stop => trivial
  | ask r go ih => exact ⟨ok.1.permits can, fun y ↦ ih _ (ok.2 y) (ok.1.next can y)⟩

theorem Only.perform {qs : List (Request U)} (good : ∀ r ∈ qs, Simple us r)
    (guess : Round.Judge U P n) (hs : List (Response U P n)) :
    Only us (Wave.perform (fun h ↦ .stop (guess h)) qs hs) := by
  induction qs generalizing hs with
  | nil => trivial
  | cons r qs ih => exact ⟨good _ List.mem_cons_self,
      fun _ ↦ ih (fun _ hit ↦ good _ (List.mem_cons_of_mem _ hit)) _⟩

theorem individual_finish (s : Individual.Plan U h) : ∀ r ∈ Individual.finish us s, Simple us r := by
  intro r hit
  rcases List.mem_append.mp hit with moves | snapshots
  · obtain ⟨u, _, taken⟩ := List.mem_flatMap.mp moves
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp taken
    trivial
  · obtain ⟨u, mem, rfl⟩ := List.mem_map.mp snapshots
    exact (List.mem_filter.mp mem).1

def individual (us : List U) (s : Individual.Rules U P n h) : Rules U P n :=
  ⟨s.read, after s.late (Individual.finish us) s.guess⟩

theorem uniform (us : List U) (s : Individual.Rules U P n h) :
    Uniform us (individual us s).tail :=
  fun _ can hs ↦ (Only.perform (individual_finish (s.late hs)) s.guess hs).follows can

variable [DecidableEq U] (a b : U) (xs : List U) (p : Nat) (watch : Watch)

theorem from_individual (s : Individual.Rules U P n h) :
    Observable a b xs p watch (individual (a :: b :: xs) s) :=
  Uniform.observable _ _ _ _ _ _ (uniform _ _)

theorem covered_individual (s : Individual.Rules U P n h) :
    Covered a b xs (Individual.player a b xs p watch s) :=
  one _ _ _ _ _ (from_individual _ _ _ _ _ s)

namespace Family

open Wide

variable {P : Nat → Suite} {bits m q : Nat → Nat} {A : Derived.Actors P bits (All.count m) q}

theorem of_individual (ok : Individual.Family.Allowed m q A) : Allowed m q A := by
  refine ⟨ok.limit, fun z tag pk ↦ ?_⟩
  obtain ⟨j, p, h, watch, s, eq⟩ := ok.behavior z tag pk
  exact ⟨j, p, watch, _, from_individual _ _ _ _ _ s, eq⟩

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
