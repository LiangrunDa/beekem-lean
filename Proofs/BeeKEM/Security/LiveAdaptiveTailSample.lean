module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n h : Nat}

def fixed (P : Suite) (n : Nat) (plan : Plan U h) : Rules U P n h :=
  ⟨fun _ _ _ ↦ true, fun _ ↦ plan, fun _ ↦ true⟩

variable [DecidableEq U] {I : Public.Inputs U P} {a b x : U} {xs : List U} {p i : Nat}
    {watch : Watch} {g d : Public.Group U P} {plan : Plan U h} {tr : Transcript U}

theorem full (I : Public.Inputs U P) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (c : U → Nat) (tree : Tree U P)
    (g : Public.Group U P) (e j : Nat) (hs : List (Response U P n)) (us : List U) :
    (window I out t w (fun _ ↦ false) (fun _ _ _ ↦ true) c tree g e j hs us).1 = records c e us := by
  induction us generalizing g e j hs with
  | nil => rfl
  | cons u us ih => exact congrArg (List.cons _) (congrArg (List.cons _) (ih _ _ _ _))

def Realized (I : Public.Inputs U P) (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (plan : Plan U h) (tr : Transcript U) : Prop :=
  let us := a :: b :: xs
  let e := target p xs.length
  ∃ g d, Completed I a b xs p watch g d (records (counter a e) e us)
    plan.times plan.expose tr ∧ tr.guess = true

namespace Realized

variable (ok : Realized I a b xs p watch plan tr)
include ok

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length

theorem event (hit : (x,i) ∈ (us).zipIdx e) :
    Query.update x i ∈ tr.log ∧ Query.challenge x (counter a e x) i ∈ tr.log := by
  obtain ⟨_, _, complete, _⟩ := ok
  refine ⟨complete.posted hit, ?_⟩
  rw [complete.log]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(x,i), hit, List.mem_cons_of_mem _ List.mem_cons_self⟩)))

theorem scored (k : Nat) (hit : (x,i) ∈ (us).zipIdx e) :
    Screen.Accept k (i - 1) tr ↔ Ready k (us) plan.times plan.expose := by
  have ask := (ok.event hit).2
  obtain ⟨_, _, complete, yes⟩ := ok
  exact complete.scored ask yes

theorem counted (k : Nat) : Game.Accept k true tr ↔ Ready k (us) plan.times plan.expose := by
  have hit : (a,e) ∈ (us).zipIdx e := List.mem_cons_self
  have ask := (ok.event hit).2
  obtain ⟨_, _, complete, yes⟩ := ok
  exact ⟨fun score ↦ complete.necessary score.1 ask,
    fun enough ↦ ⟨complete.safe enough, yes⟩⟩

theorem disclosed :
    (∃ v, Query.compromise x v ∈ tr.log ∧ Seen (us) e v) ↔ x ∈ us ∧ plan.expose x = true := by
  obtain ⟨_, _, complete, _⟩ := ok
  exact complete.late_iff

theorem early : Query.compromise a (earlyView (p+1)) ∈ tr.log := by
  obtain ⟨_, _, complete, _⟩ := ok
  exact complete.early

end Realized

def selective (k : Nat) (leak : U → Bool) : Plan U k :=
  ⟨fun u ↦ if leak u then Fin.last k else 0, leak⟩

omit [DecidableEq U] in
theorem selective_ready (k : Nat) (leak : U → Bool) (us : List U) (pos : 0 < k) :
    Ready k us (selective k leak).times (selective k leak).expose := by
  intro u _ chosen
  change leak u = true at chosen
  exact ⟨pos, by simp [selective, Plan.times, chosen]⟩

section Run

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (x : Ω) (t : Nat → Bits n) (w : Nat → Bool) (p : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (plan : Plan U h)
include good

theorem fixed_derived :
    Realized (D.publicInputs x) a b xs p watch plan
      ((D.derived f).game.run (player a b xs p watch (fixed P n plan)) k w (x,t)) := by
  obtain ⟨g, d, done, yes⟩ := derived k t w p watch (fixed P n plan) D f x good
  dsimp only [wave, round, fixed] at done
  rw [full] at done
  exact ⟨g, d, done, yes⟩

theorem fixed_original :
    Realized (D.publicInputs x) a b xs p watch plan
      (D.controller.source.game.run (player a b xs p watch (fixed P n plan)) k w (x,t)) := by
  rw [← D.original]
  exact fixed_derived D Data.unchanged k x t w p watch good plan

omit plan

theorem selective_derived (leak : U → Bool) (pos : 0 < k) :
    let A := player a b xs p watch (fixed P n (selective k leak))
    let result := (D.derived f).game.run A k w (x,t)
    Query.compromise a (earlyView (p+1)) ∈ result.log ∧
      (∀ u i, (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) →
        Screen.Accept k (i-1) result) ∧
      ∀ y ∈ a :: b :: xs,
        (∃ v, Query.compromise y v ∈ result.log ∧ Seen (a :: b :: xs) (target p xs.length) v) ↔
          leak y = true := by
  have ok := fixed_derived D f k x t w p watch good (selective k leak)
  exact ⟨ok.early, fun _ _ hit ↦ (ok.scored k hit).mpr (selective_ready _ _ _ pos),
    fun _ mem ↦ ok.disclosed.trans (and_iff_right mem)⟩

theorem selective_original (leak : U → Bool) (pos : 0 < k) :
    let A := player a b xs p watch (fixed P n (selective k leak))
    let result := D.controller.source.game.run A k w (x,t)
    Query.compromise a (earlyView (p+1)) ∈ result.log ∧
      (∀ u i, (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) →
        Screen.Accept k (i-1) result) ∧
      ∀ y ∈ a :: b :: xs,
        (∃ v, Query.compromise y v ∈ result.log ∧ Seen (a :: b :: xs) (target p xs.length) v) ↔
          leak y = true := by
  rw [← D.original]
  exact selective_derived D Data.unchanged k x t w p watch good leak pos

end Run

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
