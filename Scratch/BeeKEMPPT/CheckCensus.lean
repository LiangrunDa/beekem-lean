module
import Proofs.BeeKEM.PPT.Frontier

section BeeKEMUniformCensus

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT
open Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z}
    (box : Boxes p) (hk : HKR S W) (se : SingleCPA S W)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (err : Negligible S.honestError)
include box hk se room err

open Levels.Online Classical

example (client : FlexClient (channel S W m) W T) (d : Nat) (Y : Census.Shelf P m q r)
    (fast : Census.Fast S Y) :
    FlexSecure hh S T ↔ UniformSmall (Residual.magnitude (fun z k ↦
      let w := Oracle.RandomBits.clipped q z k
      ∑ i : Wide.Slot (q z), Lottery.Retry.mean fun j : Training.Draws S m q z ↦
        ∑ l ∈ Census.pool S T Y (Census.cheap m q d) z w i j,
          ∑ u ∈ (Finset.range (q z + 1)).filter (fun u ↦ Census.Asks u l),
            ∑ v ∈ (Finset.range (q z + 1)).filter (fun v ↦ Census.Reads v l),
              let f := Census.matrix S T Y z w i j
              (f u (v+1) l - f u v l) - (f (u+1) (v+1) l - f (u+1) v l))) :=
  client.mixed_iff box hk se room err d fast

example (client : FlexClient (channel S W m) W T)
    (ok : ∀ e, ∃ (Y : Census.Shelf P m q r) (d : Nat) (ε : Nat → ℝ), Census.Fast S Y ∧
      Accuracy e (fun z _ ↦ ENNReal.ofReal (ε z)) ∧ ∀ᶠ z in Filter.atTop,
        0 ≤ ε z ∧ Census.Estimates S T (Census.change Y T) (Census.cheap m q d) z (ε z)) :
    FlexSecure hh S T :=
  client.secure_of_approx box hk se room err ok

example (a : Machine.Program) (d : Nat)
    (ok : ∀ᶠ z in Filter.atTop, Census.Equal S (Machine.tagged a (channel S W m) W q r)
      (fun z _ _ ↦ S.fill z) (Census.cheap m q d) z) :
    FlexSecure hh S (Machine.tagged a (channel S W m) W q r) :=
  Machine.secure_of_equal_cells box hk se room err a ok

end BeeKEMUniformCensus
