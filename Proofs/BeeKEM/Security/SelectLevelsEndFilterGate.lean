module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesAll
public import Proofs.BeeKEM.Security.LiveAgreementObservePolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
variable {U Y σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

abbrev Test (U : Type) := Transcript U → Tick Bool

def snapshot (s : Observe.State U) (b : Bool) : Transcript U := ⟨s.dag,s.log,b,false⟩

def judge (F : Test U) (s : Observe.State U) (b : Bool) :=
  b && (F (snapshot s b)).value

def gate (F : Test U) (s : Observe.State U) : Strategy U Y → Strategy U Y
  | .stop b => .stop (judge F s b)
  | .ask r next => .ask r (fun y ↦ gate F (Observe.step s r).value (next y))

def wrap (F : Test U) (A : Game.Player U Y) : Game.Player U Y :=
  fun y ↦ gate F Observe.start (A y)

def accept (F : Test U) (t : Transcript U) : Transcript U :=
  {t with guess := t.guess && (F (Public.visible t)).value}

variable (F : Test U) (G : Machine U Ω P n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem execute (s : Observe.State U) (j : Nat) (st : Backend U Ω P)
    (a : Strategy U (Response U P n)) :
    G.execute k ω w j st (gate F s a) =
      let t := G.execute k ω w j st a
      let last := (Observe.run s ((frames G k ω w j st a).map Frame.request)).value
      {t with guess := judge F last t.guess} := by
  induction a generalizing s j st with
  | stop => rfl
  | ask r next ih =>
    rw [gate,Game.execute,Game.execute,Agreement.frames]
    dsimp only [List.map,Observe.run,Transcript.record]
    rw [ih]
    rfl

theorem actual (D : Data U Ω P n) (f : Transform Ω n)
    (A : Game.Player U (Response U P n)) :
    (D.derived f).game.run (wrap F A) k w ω =
      accept F ((D.derived f).game.run A k w ω) := by
  let G := (D.derived f).game
  let t := G.run A k w ω
  let s := (Observe.run Observe.start ((journal G k ω w A).map Frame.request)).value
  have sound := Observe.observes D f k ω w A
  have eq : snapshot s t.guess = Public.visible t := by
    unfold snapshot
    rw [show s.dag = t.dag from sound.2,show s.log = t.log from sound.1]
    rfl
  change G.execute k ω w 0 (G.init k ω).1 (gate F Observe.start (A (G.init k ω).2)) = _
  rw [execute]
  change {t with guess := judge F s t.guess} = accept F t
  rw [judge,eq]
  rfl

omit [DecidableEq U] in
theorem visible_accept (t : Transcript U) :
    Public.visible (accept F t) = accept F (Public.visible t) := rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.EndFilter
