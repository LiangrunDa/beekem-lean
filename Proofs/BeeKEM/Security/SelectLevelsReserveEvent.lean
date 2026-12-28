module

public import Proofs.BeeKEM.Security.SelectLevelsReserveOne

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Batch.Path

def part (d : Plan m q) (k : Nat) (i : Slot q) (A : Veil.Player (User m) P n) :=
  EndFilter.wrap (test (values d) k i.val) A

theorem limited {U Y : Type} [DecidableEq U] {a : Strategy U Y} (ok : a.Within q)
    (F : EndFilter.Test U) (s : Observe.State U) :
    (EndFilter.gate F s a).Within q := by
  induction a generalizing q s with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [EndFilter.gate]
      exact fun y ↦ ih y (ok y) _

theorem budget (d : Plan m q) (k : Nat) (i : Slot q) {A : Veil.Player (User m) P n}
    (lim : Game.QueryBound A j) : Game.QueryBound (part d k i A) j :=
  fun y ↦ limited (lim y) _ _

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Veil.Player (User m) P n) (k : Nat) (b : Bool) (i : Slot q)

def event (d : Plan m q) :=
  D.derivedEvent f (fun x ↦ part d k i (B x)) k b

theorem member (d : Plan m q) (ω : Coins Ω (Bits n)) :
    ω ∈ event D f B k b i d ↔
      let t := (D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω
      Screen.Accept k i.val t ∧ plan i t = d := by
  let t := (D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω
  change Game.Accept k true ((D.derived f).game.run (EndFilter.wrap (test (values d) k i.val)
    (B ω.1)) k (fun _ ↦ b) ω) ↔ Screen.Accept k i.val t ∧ plan i t = d
  rw [EndFilter.actual,Game.Accept,tested,plan_eq]
  exact and_iff_right_of_imp fun h ↦ h.1.1.1

theorem equivalent {a : Target.Choice m q} (d : Plan m q) (pos : 0 < k)
    (ok : ∀ x, Target.Before a (B x)) :
    D.derivedEvent f (fun x ↦ simulateOne fill d k a.2.2.1 (B x)) 1 b =
      event D f B k b a.2.2.1 d := by
  ext ω
  exact (one fill D f k ω (fun _ ↦ b) d pos (ok ω.1)).trans
    (member D f B k b _ d ω).symm

def included (L : Finset (Plan m q)) (k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ plan i t ∈ L

theorem split (L : Finset (Plan m q)) :
    Endpoint.actual D f B k (fun _ ↦ included L k i) b =
      ⋃ d ∈ L, event D f B k b i d := by
  ext ω
  let t := (D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω
  change (Screen.Accept k i.val t ∧ plan i t ∈ L) ↔ _
  simp only [Set.mem_iUnion]
  constructor
  · exact fun h ↦ ⟨plan i t,h.2,(member D f B k b i _ ω).mpr ⟨h.1,rfl⟩⟩
  rintro ⟨d,hd,yes⟩
  obtain ⟨good,eq⟩ := (member D f B k b i d ω).mp yes
  exact ⟨good,eq.symm ▸ hd⟩

theorem disjoint {d r : Plan m q} (ne : d ≠ r) :
    Disjoint (event D f B k b i d) (event D f B k b i r) := by
  refine Set.disjoint_left.mpr fun ω u v ↦ ?_
  exact ne (((member D f B k b i _ ω).mp u).2.symm.trans ((member D f B k b i _ ω).mp v).2)

theorem mass [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (Coins Ω (Bits n))) [IsFiniteMeasure μ] (L : Finset (Plan m q)) :
    μ.real (Endpoint.actual D f B k (fun _ ↦ included L k i) b) =
      ∑ d ∈ L, μ.real (event D f B k b i d) := by
  rw [split]
  exact measureReal_biUnion_finset (fun _ _ _ _ ↦ disjoint D f B k b i)
    (fun _ _ ↦ D.derived_measurable f _ k b)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
