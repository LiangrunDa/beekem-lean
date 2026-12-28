module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivate
public import Proofs.BeeKEM.Security.PhasePrivateGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Rotation

open IdealSecret SingleChallenge Wide Wide.Select MeasureTheory
open Phase.Private (Original Tagged)
open Phase.Learning
open Phase.Learning.BatchFit.Prune
open Polar.Stagger (Dispatch States)
open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {P : Nat → Suite} {bits m q r h u : Nat → Nat}

open Phase.Private (rawGame rawActor flexGame flexActor protocol)

variable (S : Sampling.Setup P bits) (hh : ∀ z, 0 < h z)

theorem run_raw (A : Raw P bits m r) (q : Nat → Nat) (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P bits m q h r z) :
    (rawGame S hh m q r z).run (rawActor (direct A) q z) k w x =
      ((protocol S hh m q z).derived Data.unchanged).game.run
        ((Phase.Private.read A z x.1).value.machine.player (q z+1)) k w x.2 := by
  simp only [rawGame,rawActor,Phase.Private.run,Data.original]
  rfl

theorem run_flex (T : Flex P bits m q r) (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P bits m q h r z) :
    (flexGame S hh m q r z).run (flexActor (tagged T) z) k w x =
      ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).game.run
        (((Phase.Private.read T z x.1).value (Derived.tags x.2.1)).value.machine.player (q z+1)) k w x.2 := by
  simp only [flexGame,flexActor,Phase.Private.run,Source.compiled_run]
  rfl

theorem raw_verified (A : Raw P bits m r) (q : Nat → Nat) (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P bits m q h r z) :
    Verified (q z) k ((rawGame S hh m q r z).run (rawActor (direct A) q z) k w x) := by
  rw [run_raw]
  have eq := no_stops (protocol S hh m q z) Data.unchanged k x.2 w (Phase.Private.read A z x.1).value (q z)
  exact ⟨of_dispatch _ _ _ _ _ _ _ _,eq.1,eq.2⟩

theorem flex_verified (T : Flex P bits m q r) (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P bits m q h r z) :
    Verified (q z) k ((flexGame S hh m q r z).run (flexActor (tagged T) z) k w x) := by
  rw [run_flex]
  have eq := no_stops (protocol S hh m q z) (Derived.transform (S.enc z) (S.decode z))
    k x.2 w ((Phase.Private.read T z x.1).value (Derived.tags x.2.1)).value (q z)
  exact ⟨of_dispatch _ _ _ _ _ _ _ _,eq.1,eq.2⟩

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
