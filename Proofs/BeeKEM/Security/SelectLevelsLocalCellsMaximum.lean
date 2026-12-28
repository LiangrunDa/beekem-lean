module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsRelative

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

variable {s : Schedule q} {C : References m q} {G : Grouping m q}

variable {l c : Nat}

theorem flex_trial_missed (T : FlexCase P bits m q) (poly : ∀ z ≥ l, G.size z ≤ z^c)
    (check : FlexTrial pm pq hh S s T.d C G (a+c+1) b)
    (thin : Spread s (a+c+1+(b+2)*2+2) T.d (flexLaw hh S T)) :
    Precise s a (magnitude (flexEvent hh S T (FinalTests.event (missedTest pm pq T.d C)))) := by
  let p := FinalTests.event (missedTest pm pq T.d C)
  obtain ⟨j,le⟩ := LocalCells.maximum s T.d G p (flexScore hh S T) (flex_additive hh S T)
  let u := region pm pq T.d C G j
  let X := selectFlex pq s u T
  have low : Spread s (a+c+1+(b+2)*2+2) T.d (flexLaw hh S X) :=
    LocalCells.spread_mono (u := u) thin (flex_weight pq s hh S T u)
  have good := flex_trial_precise pm pq check j X rfl (flex_same pq s u T) low
  apply LocalCells.scale poly _ good
  intro z
  have eq : flexKI S hh X.player z (s.win z) =
      ENNReal.ofReal |Spot.component T.d p G (flexScore hh S T) z (s.win z) (j z)| := by
    dsimp only [X,u,region]
    rw [flex_rate,magnitude,flexEvent,event_cell]
    rfl
  rw [eq]
  exact le z

theorem raw_trial_missed (A : RawCase P bits m q) (poly : ∀ z ≥ l, G.size z ≤ z^c)
    (check : RawTrial pm pq hh S s A.d C G (a+c+1) b)
    (thin : Spread s (a+c+1+(b+2)*2+2) A.d (rawLaw hh S A)) :
    Precise s a (magnitude (rawEvent hh S A (FinalTests.event (missedTest pm pq A.d C)))) := by
  let p := FinalTests.event (missedTest pm pq A.d C)
  obtain ⟨j,le⟩ := LocalCells.maximum s A.d G p (rawScore hh S A) (raw_additive hh S A)
  let u := region pm pq A.d C G j
  let X := selectRaw pq s u A
  have low : Spread s (a+c+1+(b+2)*2+2) A.d (rawLaw hh S X) :=
    LocalCells.spread_mono (u := u) thin (raw_weight pq s hh S A u)
  have good := raw_trial_precise pm pq check j X rfl (raw_same pq s u A) low
  apply LocalCells.scale poly _ good
  intro z
  have eq : rawKI S hh X.player q z (s.win z) =
      ENNReal.ofReal |Spot.component A.d p G (rawScore hh S A) z (s.win z) (j z)| := by
    dsimp only [X,u,region]
    rw [raw_rate,magnitude,rawEvent,event_cell]
    rfl
  rw [eq]
  exact le z

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
