module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryProgram
public import Proofs.BeeKEM.Security.PhasePrivateWindowLastFront

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open Agreement.Observe.Windows (latest_safe)
open Agreement.Observe.Windows.Only (player capped)
open Window.Last (front front_eq plainOnly tagOnly)

def dual {M Q n : Nat} {P : Suite} (b : Bool) (a : Nat) (A : Derived.Tagged P n M Q) :
    Derived.Tagged P n M Q :=
  fun t ↦ vote b (Agreement.Observe.Windows.Only.player a (A t))

theorem paired {M Q H n : Nat} {P : Suite} (b : Bool) (a : Nat)
    (G : Data (User M) (Draw P M Q H) P n)
    (f : Transform (Draw P M Q H) n) (A : Derived.Tagged P n M Q)
    (k : Nat) (x : Coins (Draw P M Q H) (Bits n)) (v : Bool) :
    Joint.run k G f (dual b a A) x v = answer b (front a (Joint.run k G f A x v)) := by
  simp only [Joint.run,dual,run_vote]
  exact congrArg (answer b) (front_eq G f k x (fun _ ↦ v) (A (Derived.tags x.1)) a)

theorem accept_of_safe {U : Type} (b : Bool) (t : Transcript U) (k : Nat)
    (safe : BeePred t.dag k t.log) :
    Game.Accept k true (answer b t) ↔ if b then Game.Accept k true t else ¬ Game.Accept k true t := by
  cases b <;> cases h : t.guess <;> simp [answer,Game.Accept,safe,h]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z) (b : Bool)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

theorem read_raw (q : Nat → Nat) (z : Nat) (u : Bits (r z)) :
    (read (original q b A) z u).value.player (q z+1) =
      vote b ((read A z u).value.player (q z+1)) :=
  player_eq _ _ _

theorem read_flex (z : Nat) (u : Bits (r z)) (ids : Wide.Slot (q z) → (P z).PK) :
    Actor.select (read (tagged b T) z u).value ids =
      vote b (Actor.select (read T z u).value ids) :=
  player_eq _ _ _

theorem raw_run (a z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := rawGame S hh m q r z
    G.run (rawActor (raw b q A a) q z) k w x =
      answer b (G.run (rawActor (plainOnly q A a) q z) k w x) := by
  simp only [rawGame,rawActor,run,raw,read_raw,run_vote]

theorem flex_run (a z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := flexGame S hh m q r z
    G.run (flexActor (flex b T a) z) k w x =
      answer b (G.run (flexActor (tagOnly T a) z) k w x) := by
  simp only [flexGame,flexActor,run,Source.compiled_run,flex,read_flex,run_vote]

theorem raw_visible (a z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := rawGame S hh m q r z
    Public.visible (G.run (rawActor (raw b q A a) q z) k w x) =
      answer b (front a (Public.visible (G.run (rawActor A q z) k w x))) := by
  simp only [raw,read_raw,run_vote,rawGame,rawActor,run,plainOnly,rawActor_guard]
  have h := front_eq (protocol S hh m q z) Data.unchanged k x.2 w
    ((read A z x.1).value.player (q z+1)) a
  rw [Data.original] at h
  exact congrArg (answer b) h

theorem flex_visible (a z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := flexGame S hh m q r z
    Public.visible (G.run (flexActor (flex b T a) z) k w x) =
      answer b (front a (Public.visible (G.run (flexActor T z) k w x))) := by
  simp only [flex,read_flex,run_vote,flexGame,flexActor,run,Source.compiled_run,tagOnly,flexActor_guard]
  exact congrArg (answer b) (front_eq (protocol S hh m q z)
    (Derived.transform (S.enc z) (S.decode z)) k x.2 w
    (Actor.select (read T z x.1).value (Derived.tags x.2.1)) a)

theorem raw_accept (z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := rawGame S hh m q r z
    let E := Game.Accept k true (G.run (rawActor A q z) k w x)
    Game.Accept k true (G.run (rawActor (raw b q A (clipped q z k)) q z) k w x) ↔
      if b then E else ¬ E := by
  simp only [raw,read_raw,run_vote,rawGame,rawActor,run,plainOnly,rawActor_guard]
  have cap := Agreement.Observe.Windows.Only.capped (protocol S hh m q z) Data.unchanged k
    x.2 w ((read A z x.1).value.player (q z+1)) ((read A z x.1).value.queryBound _)
  rw [Data.original] at cap
  obtain ⟨log,dag,hit⟩ := cap
  rw [accept_of_safe b _ k]
  · erw [hit]
  erw [dag,log]
  exact latest_safe _ _

theorem flex_accept (z k : Nat) (x : Sample P bits m q h r z) (w : Nat → Bool) :
    let G := flexGame S hh m q r z
    let E := Game.Accept k true (G.run (flexActor T z) k w x)
    Game.Accept k true (G.run (flexActor (flex b T (clipped q z k)) z) k w x) ↔
      if b then E else ¬ E := by
  simp only [flex,read_flex,run_vote,flexGame,flexActor,run,Source.compiled_run,tagOnly,
    flexActor_guard]
  obtain ⟨log,dag,hit⟩ := Agreement.Observe.Windows.Only.capped (protocol S hh m q z)
    (Derived.transform (S.enc z) (S.decode z)) k x.2 w
    (Actor.select (read T z x.1).value (Derived.tags x.2.1))
    (Actor.select_queries (read T z x.1).value (Derived.tags x.2.1))
  rw [accept_of_safe b _ k]
  · erw [hit]
  erw [dag,log]
  exact latest_safe _ _

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
