module

public import Proofs.BeeKEM.Security.SelectLevelsVetoBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Y W : Type} {d j k u v : Nat}

variable (C : Actor U (Response U P n) σ) (p : Check U (Response U P n) σ) (c : Nat)

inductive Prefix : Nat → List P.PK → σ → Prop
  | start (y : Response U P n) : Prefix 0 [] (C.boot y).value
  | after {i l s r} (seen : Prefix i l s) (go : (C.move s).value = .inr r)
      (y : Response U P n) (allow : (p s r y).value = true) :
      Prefix (i+1) (Collect.advance c l r y) (C.resume s y).value

def Local (q : Nat) : Prop :=
  ∀ d l s, Prefix C p c d l s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ (z : Snapshot U P) (fill : P.SK),
      let r := Request.compromise x
      let y : Response U P n := .inl (.snapshot z)
      let t := Collect.masked fill l r y
      (p s r t).value = (p s r y).value ∧
        ((p s r y).value = true → (C.resume s t).value = (C.resume s y).value)

variable {C p c} {l : List P.PK} {t : Bool × σ}

theorem prefix_of_history (seen : Collect.History (machine C p true) c d l t)
    (on : t.1 = true) : Prefix C p c d l t.2 := by
  induction seen with
  | start y => exact .start y
  | @after i keys state r _ go y ih =>
    rcases state with ⟨_|_,s⟩
    · contradiction
    have req := (live go).2
    cases h : (p s r y).value with
    | false => rw [rejected req y h] at on; contradiction
    | true =>
      rw [passed req y h]
      exact .after (ih rfl) req y h

theorem Local.clean (ok : Local C p c q) :
    Collect.Local (machine C p true) c q := by
  rintro d l ⟨_|_,s⟩ seen lt x go z fill
  · contradiction
  have req := (live go).2
  obtain ⟨same,eq⟩ := ok d l s (prefix_of_history seen rfl) lt x req z fill
  let r := Request.compromise x
  let y : Response U P n := .inl (.snapshot z)
  let b := Collect.masked fill l r y
  change ((machine C p true).resume (true,s) b).value =
    ((machine C p true).resume (true,s) y).value
  cases h : (p s r y).value with
  | false => rw [rejected req b (same.trans h),rejected req y h]
  | true => rw [passed req b (same.trans h),passed req y h,eq h]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
