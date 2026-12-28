module

public import Proofs.BeeKEM.Security.VisibleRouteSquarePolicy
public import Proofs.BeeKEM.Security.VisibleRouteNarrowScreen
public import Proofs.BeeKEM.Security.VisibleRouteSquareValue
public import Proofs.BeeKEM.Security.VisibleRouteSquareChain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Oracle.RandomBits (clipped)
open Phase.Private.Window
open Levels.Online
open Agreement
open Residual (magnitude)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}

open Pinned (Schedule)
open ByRequest.Static
open scoped ENNReal

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
include pm pq room ok pr

variable (w : Schedule q)

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_low (ready : FlexFast T)
    (a j : Nat → Nat) (steps : ∀ z, j z ≤ 2 * a z + 1) (few : ∃ d, ∀ z, a z ≤ d) :
    Negligible fun z ↦ ENNReal.ofReal
      |flexSquare hh S (FinalTests.tagged (fullCheck pm pq).test w.win T) w z (a z) (j z)| := by
  obtain ⟨d,bound⟩ := few
  exact flex_screen (hh := hh) pm pq room ok pr w (shorter w a) (squares m pq w a j)
    sec ready (square_fits pq w bound steps)

theorem flex_square (ready : FlexFast T)
    (high : Late (flexSquare hh S (FinalTests.tagged (fullCheck pm pq).test w.win T) w)) :
    Negligible fun z ↦ ENNReal.ofReal
      |totalFlex hh S (FinalTests.tagged (fullCheck pm pq).test w.win T) z (w.win z)| := by
  have all := square_chain pq _ (flex_shift hh S (FinalTests.tagged (fullCheck pm pq).test w.win T) w)
    (flex_low (hh := hh) pm pq room ok pr w sec ready) high
  simpa only [flex_end] using all

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_low (ready : RawFast q A)
    (a j : Nat → Nat) (steps : ∀ z, j z ≤ 2 * a z + 1) (few : ∃ d, ∀ z, a z ≤ d) :
    Negligible fun z ↦ ENNReal.ofReal
      |rawSquare hh S q (FinalTests.original (fullCheck pm pq).test w.win A) w z (a z) (j z)| := by
  obtain ⟨d,bound⟩ := few
  exact raw_screen (hh := hh) pm pq room ok pr w (shorter w a) (squares m pq w a j)
    sec out ready (square_fits pq w bound steps)

theorem raw_square (ready : RawFast q A)
    (high : Late (rawSquare hh S q (FinalTests.original (fullCheck pm pq).test w.win A) w)) :
    Negligible fun z ↦ ENNReal.ofReal
      |totalRaw m q h hh S (FinalTests.original (fullCheck pm pq).test w.win A) z (w.win z)| := by
  have all := square_chain pq _ (raw_shift hh S q (FinalTests.original (fullCheck pm pq).test w.win A) w)
    (raw_low (hh := hh) pm pq room ok pr w sec out ready) high
  simpa only [raw_end] using all

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
