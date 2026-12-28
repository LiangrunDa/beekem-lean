module

public import Proofs.BeeKEM.Security.SelectLevelsCollectSim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
open LateKeys (Bound Ceiling)

variable (fill : P.SK) (c : Nat) {s : Syntax.State U} {a : Strategy U (Response U P n)}

theorem bounded (ok : Bound c s a) (l : Bag P) : Bound c s (gather fill c l a) := by
  induction a generalizing s l with
  | stop => trivial
  | ask r next ih =>
    rw [Bound] at ok
    rw [gather,Bound]
    refine ⟨ok.1,?_⟩
    intro y
    cases act : probe c r y with
    | none => exact ih _ (ok.2 _) _
    | some pair =>
      rcases pair with ⟨x,p⟩
      dsimp only
      rw [Bound]
      refine ⟨(fun _ _ eq ↦ nomatch eq),?_⟩
      have same (t : Syntax.State U) : (Syntax.step t (.compromise x)).state = t := by
        cases t <;> rfl
      rw [same]
      exact fun _ ↦ ih _ (ok.2 _) _

theorem original (ok : Bound c s a) (l : List P.PK) : Bound c s (adapt fill c l a) := by
  induction a generalizing s l with
  | stop => trivial
  | ask r next ih =>
    rw [Bound] at ok
    rw [adapt,Bound]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _⟩

theorem gate (F : EndFilter.Test U) (v : Observe.State U) (l : List P.PK)
    (a : Strategy U (Response U P n)) :
    adapt fill c l (EndFilter.gate F v a) = EndFilter.gate F v (adapt fill c l a) := by
  induction a generalizing v l with
  | stop => rfl
  | ask r next ih => simp only [adapt,EndFilter.gate,ih]

theorem commute (F : EndFilter.Test U) (A : Veil.Player U P n) :
    player fill c (EndFilter.wrap F A) = EndFilter.wrap F (player fill c A) :=
  funext fun _ ↦ gate fill c F _ _ _

def inner (k : Nat) (A : Veil.Player U P n) :=
  Redact.overlay fill k (collect fill c (EndFilter.wrap (Veil.test k) A))

theorem ceiling (k : Nat) {A : Veil.Player U P n} (ok : Ceiling c A) :
    Ceiling c (inner fill c k A) :=
  fun y ↦ (bounded fill c ((ok y).gate (Veil.test k) Observe.start) []).extend fill k y none

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
