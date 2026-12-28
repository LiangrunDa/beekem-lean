module

public import Proofs.BeeKEM.Security.SelectLevelsInstantRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Reserve (Policy skip)

open Collect (Bag learn cached)

variable {α : Type} [Policy U α] (d : α) (fill : P.SK)

theorem same_keys (sk : P.PK → P.SK) (x : U) (s : Snapshot U P)
    (l : List (P.PK × P.SK)) (eq : l.map Prod.fst = s.held.map Prod.fst) :
    FirstKey.answer (n := n) sk (.compromise x) (.inl (.snapshot {s with held := l})) =
      FirstKey.answer sk (.compromise x) (.inl (.snapshot s)) := by
  have h := congrArg (List.map (fun p ↦ (p,sk p))) eq
  simp only [List.map_map,Function.comp_def] at h
  simp only [FirstKey.answer,h]

theorem gather (l : Bag P) (a : Strategy U (Response U P n)) :
    Ready (flags d) none (Reserve.gather d fill l a) := by
  induction a generalizing l with
  | stop => exact rfl
  | ask r next ih =>
    rw [Reserve.gather,Ready]
    refine ⟨fun _ e ↦ (nomatch e),?_,?_⟩
    · rintro _ x rfl s v eq
      simp only [Reserve.probe,same_keys _ _ _ v eq]
    intro y
    rw [pending,probe_flags]
    cases Reserve.probe d r y with
    | none => exact ih _ _
    | some pair =>
      rcases pair with ⟨x,p⟩
      rw [Ready]
      refine ⟨?_,fun e ↦ (nomatch e),fun z ↦ ih _ _⟩
      intro z eq
      exact congrArg Request.compromise (Option.some.inj eq)

theorem available (l : Bag P) (A : Veil.Player U P n) :
    Available (flags d) (Reserve.collect d fill l A) :=
  fun _ ↦ gather d fill l _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
