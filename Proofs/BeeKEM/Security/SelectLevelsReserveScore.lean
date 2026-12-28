module

public import Proofs.BeeKEM.Security.SelectLevelsReserveTest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}
variable {α : Type} [Policy U α]

variable (d : α) (fill : P.SK)

theorem gate (F : EndFilter.Test U) (v : Observe.State U) (l : List P.PK)
    (a : Strategy U (Response U P n)) :
    adapt d fill l (EndFilter.gate F v a) = EndFilter.gate F v (adapt d fill l a) := by
  induction a generalizing v l with
  | stop => rfl
  | ask r next ih => simp only [adapt,EndFilter.gate,ih]

theorem commute (F : EndFilter.Test U) (l : List P.PK) (A : Veil.Player U P n) :
    player d fill l (EndFilter.wrap F A) = EndFilter.wrap F (player d fill l A) :=
  funext fun _ ↦ gate d fill F _ _ _

variable {β : Type} [Policy (User m) β] (d : β)
    {i : Target.Choice m q} {A : Veil.Player (User m) P n}

theorem fixed {v : Target.ViewState (User m)}
    {a : Strategy (User m) (Response (User m) P n)} (ok : Target.Fixed i j v a)
    (l : List P.PK) : Target.Fixed i j v (adapt d fill l a) := by
  induction a generalizing j v l with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at ok
    rw [adapt,Target.Fixed]
    exact ⟨ok.1,fun _ ↦ ih _ (ok.2 _) _⟩

theorem before (ok : Target.Before i A) (l : List P.PK) :
    Target.Before i (player d fill l A) := fun y ↦ fixed fill d (ok y) l

variable (d : User m → Nat)

def inner (k j : Nat) (l : Collect.Bag P) (A : Veil.Player (User m) P n) :=
  LateKeys.sanitize fill 0
    (Redact.overlay fill k (collect d fill l (EndFilter.wrap (test d k j) A)))

theorem aligned_iff {t u : Transcript (User m)} (pos : 0 < k)
    (rel : Aligned d t (EndFilter.accept (test d k i.2.2.1.val) u))
    (log : Timing.EntryLog u.dag u.log) (atI : Target.At i 0 u.log) :
    Game.Accept 1 true t ↔ Scored d k i.2.2.1.val u := by
  rw [← tested,← rel.guess]
  refine ⟨fun h ↦ h.2,fun yes ↦ ⟨?_,yes⟩⟩
  have ok := (tested d k i.2.2.1.val u).mp (rel.guess.symm.trans yes)
  have ext : More d u.dag t.log u.log := rel.dag ▸ rel.log
  rw [show t.dag = u.dag from rel.dag]
  refine ext.safe log ok.1.1.1 pos ?_
  intro x j e ask
  rw [(atI.index ask).2.2]
  exact ok.2

theorem score (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (pos : 0 < k) (ok : Target.Before i A)
    {l : List P.PK} (registered : ∀ x, D.initial ω.1 x ∈ l) :
    let G := (D.derived f).game
    let B := inner fill d k i.2.2.1.val (Collect.book (D.keys ω.1).sk l) A
    Game.Accept 1 true (G.run B 1 w ω) ↔ Scored d k i.2.2.1.val (G.run A k w ω) := by
  have le : 1 ≤ k := pos
  have eq := (Narrow.rebuilt fill 0 1 k D f ω w
    (collect d fill (Collect.book (D.keys ω.1).sk l) (EndFilter.wrap (test d k i.2.2.1.val) A))).1
  rw [min_eq_left le] at eq
  dsimp only [inner]
  rw [(Narrow.run D f ω w le _).accept,eq]
  have rel := actual fill d D f k ω w pos l (EndFilter.wrap (test d k i.2.2.1.val) A)
  dsimp only at rel
  rw [commute,EndFilter.actual] at rel
  exact (aligned_iff d pos rel (Timing.entries_derived D k ω w _ f)
    ((before fill d ok l).run D f k ω w)).trans
      (matches_iff fill d D f k ω w A registered _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
