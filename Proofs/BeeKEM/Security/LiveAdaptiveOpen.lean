module

public import Proofs.BeeKEM.Security.LiveAdaptiveReveal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

namespace Free

variable {Ω : Type} {n h : Nat} [DecidableEq U] {a b : U} {xs : List U}

structure PublicOnly (a b : U) (xs : List U) (k p : Nat) (tr : Transcript U) : Prop where
  none : challengeCount tr.log = 0
  allowed : BeePred tr.dag k tr.log
  updates : ∀ u i, (u,i) ∈ (a :: b :: xs).zipIdx (target p xs.length) →
    Query.update u i ∈ tr.log ∧ Query.reveal u (counter a (target p xs.length) u) ∈ tr.log
  noTarget : ∀ i, ¬ Screen.Accept k i tr
  early : Query.compromise a (earlyView (p+1)) ∈ tr.log
  late : ∀ u ∈ a :: b :: xs, ∃ v, Query.compromise u v ∈ tr.log ∧
    ∀ y j, (y,j) ∈ (a :: b :: xs).zipIdx (target p xs.length) → j ∈ v

theorem publicOnly {k p : Nat} {watch : Watch} {s : Rules U P n h} {tr : Transcript U}
    (path : Path a b xs p watch s.compile tr) (none : challengeCount tr.log = 0) :
    PublicOnly a b xs k p tr := by
  have no (u : U) (c i : Nat) : Query.challenge u c i ∉ tr.log :=
    fun hit ↦ List.countP_eq_zero.mp none _ hit rfl
  refine ⟨none, fun u c i ask ↦ (no u c i ask).elim, ?_, ?_, path.early.1, fun _ mem ↦ path.late mem⟩
  · intro u i hit
    obtain ⟨up, read⟩ := path.reading hit
    exact ⟨up, (read.resolve_left (no _ _ _)).2⟩
  · intro i accepted
    obtain ⟨u, c, hit⟩ := accepted.2.1
    exact no _ _ _ hit

variable (D : Data U Ω P n) (f : Transform Ω n) (x : Ω) (t : Nat → Bits n) (w : Nat → Bool)
    (s : Rules U P n h) (k p : Nat) (watch : Watch) (good : (a :: b :: xs).Nodup)

include good

theorem actual :
    let I := D.publicInputs x
    let out := output D f x
    let tr := (D.derived f).game.run (player a b xs p watch s) k w (x,t)
    ∃ g d, Timeline I a b xs p g d ∧
      Public.visible tr = report I k out t w a b xs p watch s.compile g d ∧
      (PublicOnly a b xs k p tr ↔ branch I out t w s k p watch a b xs g) ∧
      (BeePred tr.dag k tr.log ↔ branch I out t w s k p watch a b xs g ∨
        0 < k ∧ k ≤ (s.rotations (collected out t w I k a b xs p watch s.compile g)).val) := by
  intro I out tr
  obtain ⟨g, d, ok, eq⟩ := derived_report D f k w x t p watch good s.compile
  have logged : tr.log = (report I k out t w a b xs p watch s.compile g d).log :=
    by have m := congrArg Transcript.log eq; exact m
  have graph : tr.dag = (report I k out t w a b xs p watch s.compile g d).dag :=
    by have m := congrArg Transcript.dag eq; exact m
  refine ⟨g, d, ok, eq, ?_, ?_⟩
  · rw [← report_open I out t w s k p watch g d good, ← logged]
    exact ⟨PublicOnly.none, publicOnly (derived p watch D f k w (x,t) good s.compile)⟩
  · rw [logged, graph, ← report_open I out t w s k p watch g d good]
    exact report_window out t w ok s.compile

theorem original_actual :
    let I := D.publicInputs x
    let out := D.rootOutput x
    let tr := D.controller.source.game.run (player a b xs p watch s) k w (x,t)
    ∃ g d, Timeline I a b xs p g d ∧
      Public.visible tr = report I k out t w a b xs p watch s.compile g d ∧
      (PublicOnly a b xs k p tr ↔ branch I out t w s k p watch a b xs g) ∧
      (BeePred tr.dag k tr.log ↔ branch I out t w s k p watch a b xs g ∨
        0 < k ∧ k ≤ (s.rotations (collected out t w I k a b xs p watch s.compile g)).val) := by
  rw [← D.original]
  exact actual D Data.unchanged x t w s k p watch good

theorem derived_all (no : ∀ u c hs, s.read u c hs = false) :
    PublicOnly a b xs k p ((D.derived f).game.run (player a b xs p watch s) k w (x,t)) := by
  obtain ⟨_, _, _, _, iff, _⟩ := actual D f x t w s k p watch good
  exact iff.mpr (constant _ _ s _ _ _ _ _ _ no)

theorem original_all (no : ∀ u c hs, s.read u c hs = false) :
    PublicOnly a b xs k p (D.controller.source.game.run (player a b xs p watch s) k w (x,t)) := by
  rw [← D.original]
  exact derived_all D Data.unchanged x t w s k p watch good no

end Free

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
