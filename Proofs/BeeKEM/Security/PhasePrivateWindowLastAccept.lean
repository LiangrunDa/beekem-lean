module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Learning.BatchFit.Prune.Sampling (Setup)
open Live.Monitor (Policy)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ τ : Nat → Type}

open Agreement.Observe.Windows (latest latest_safe)
open Agreement.Observe.Windows.Only (policy player)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune
open Learning.BatchFit.Prune.Filtered.VCD.Input

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

theorem raw_accept (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := rawGame S hh m q r z
    Game.Accept k true (G.run (rawActor (plainOnly q A (clipped q z k)) q z) k (fun _ ↦ b) x) ↔
      Game.Accept k true (G.run (rawActor A q z) k (fun _ ↦ b) x) := by
  simp only [rawGame,rawActor,run,plainOnly,rawActor_guard]
  have h := Agreement.Observe.Windows.Only.capped (protocol S hh m q z) Data.unchanged k
    x.2 (fun _ ↦ b) ((read A z x.1).value.player (q z+1)) ((read A z x.1).value.queryBound _)
  rw [Data.original] at h
  exact h.2.2

theorem flex_accept (z k : Nat) (x : Sample P bits m q h r z) (b : Bool) :
    let G := flexGame S hh m q r z
    Game.Accept k true (G.run (flexActor (tagOnly T (clipped q z k)) z) k (fun _ ↦ b) x) ↔
      Game.Accept k true (G.run (flexActor T z) k (fun _ ↦ b) x) := by
  simp only [flexGame,flexActor,run,Source.compiled_run,tagOnly,flexActor_guard]
  exact (Agreement.Observe.Windows.Only.capped (protocol S hh m q z)
    (Derived.transform (S.enc z) (S.decode z)) k x.2 (fun _ ↦ b)
    (Actor.select (read T z x.1).value (Derived.tags x.2.1))
    (Actor.select_queries (read T z x.1).value (Derived.tags x.2.1))).2.2

theorem ki_eq {U Ω Y R : Type} [MeasurableSpace Ω] (G : Game U Ω Y R)
    (μ : Measure Ω) (A B : Game.Player U R) (k : Nat)
    (eq : ∀ x b, Game.Accept k true (G.run B k (fun _ ↦ b) x) ↔
      Game.Accept k true (G.run A k (fun _ ↦ b) x)) :
    G.ki μ B k = G.ki μ A k := by
  have equal (b : Bool) : G.outputProb μ B k true (fun _ ↦ b) =
      G.outputProb μ A k true (fun _ ↦ b) :=
    congrArg μ.real (Set.ext fun x ↦ eq x b)
  rw [Game.ki,Game.ki,equal,equal]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem raw_ki (q : Nat → Nat) :
    (fun z k ↦ rawKI S hh (plainOnly q A (clipped q z k)) q z k) = rawKI S hh A q := by
  funext z k
  exact congrArg ENNReal.ofReal (ki_eq (rawGame S hh m q r z) (distribution S m q h r z)
    (rawActor A q z) (rawActor (plainOnly q A (clipped q z k)) q z) k
    (raw_accept S hh A z k))

theorem flex_ki :
    (fun z k ↦ flexKI S hh (tagOnly T (clipped q z k)) z k) = flexKI S hh T := by
  funext z k
  exact congrArg ENNReal.ofReal (ki_eq (flexGame S hh m q r z) (distribution S m q h r z)
    (flexActor T z) (flexActor (tagOnly T (clipped q z k)) z) k (flex_accept S hh T z k))

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last
