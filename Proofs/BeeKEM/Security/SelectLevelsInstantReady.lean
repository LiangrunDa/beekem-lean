module

public import Proofs.BeeKEM.Security.SelectLevelsInstantGather

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Reserve (Policy skip)

variable {p : Rule U} {a : Option U} {s : Strategy U (Response U P n)}

theorem Ready.gate (ok : Ready p a s) (F : EndFilter.Test U) (v : Observe.State U) :
    Ready p a (EndFilter.gate F v s) := by
  induction s generalizing a v with
  | stop => exact ok
  | ask r next ih =>
    rw [Ready] at ok
    rw [EndFilter.gate,Ready]
    refine ⟨ok.1,?_,fun y ↦ ih _ (ok.2.2 _) _⟩
    intro e x eq u l same
    rw [ok.2.1 e x eq u l same]

omit [DecidableEq U] in
theorem Ready.cap (ok : Ready p a s) (f : Veil.Plan U) (d : Nat) :
    Ready p a (Veil.cap f d s) := by
  induction s generalizing a d with
  | stop => exact ok
  | ask r next ih =>
    rw [Ready] at ok
    rw [Veil.cap,Ready]
    refine ⟨ok.1,?_,?_⟩
    · rintro e x rfl u l same
      apply congrArg (Veil.cap f (d+1))
      exact ok.2.1 e x rfl {u with held := u.held.take (f d x).value}
        (l.take (f d x).value) (by simp only [List.map_take,same])
    intro y
    have eq : pending p r (Veil.trim f d r y) = pending p r y := by cases r <;> rfl
    rw [← eq]
    exact ih _ (ok.2.2 _) _

omit [DecidableEq U] in
theorem restore (fill : P.SK) (k : Nat) (keys : List P.PK) {l v : List (P.PK × P.SK)}
    (same : l.map Prod.fst = v.map Prod.fst) :
    (Redact.restore fill k keys l).map Prod.fst = (Redact.restore fill k keys v).map Prod.fst := by
  have len := congrArg List.length same
  simp only [List.length_map] at len
  simp only [Redact.restore,List.map_append,List.map_take,same,List.length_take,len]

theorem Ready.extend (ok : Ready p a s) (fill : P.SK) (k : Nat)
    (hello : Response U P n) (g : Veil.Cache U P) :
    Ready p a (Redact.extend fill k hello g s) := by
  induction s generalizing a g with
  | stop => exact ok
  | ask r next ih =>
    rw [Ready] at ok
    rw [Redact.extend,Ready]
    refine ⟨ok.1,?_,?_⟩
    · rintro e x rfl u l same
      have stable : ∀ v, Veil.record g (.compromise x) (n := n) (.inl (.snapshot v)) = g :=
        fun _ ↦ by cases g <;> rfl
      rw [stable,stable]
      apply congrArg (Redact.extend fill k hello g)
      rcases hello with z|_
      · cases z with
        | ready pki =>
          let keys := Redact.publicKeys pki k g x
          exact ok.2.1 e x rfl {u with held := Redact.restore fill k keys u.held}
            (Redact.restore fill k keys l) (restore fill k keys same)
        | _ => exact ok.2.1 e x rfl u l same
      exact ok.2.1 e x rfl u l same
    intro y
    have eq : pending p r (Redact.rebuild fill k hello g r y) = pending p r y := by cases r <;> rfl
    rw [← eq]
    exact ih _ (ok.2.2 _) _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
