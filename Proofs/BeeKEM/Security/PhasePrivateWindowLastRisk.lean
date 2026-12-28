module

public import Proofs.BeeKEM.Security.PhasePrivateWindowLastFront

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

open Residual (Amount magnitude)

section
variable {P : Suite} {m q h n : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins]
    (G : Data (User m) (Draw P m q h) P n) (S : Sources P Unit)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q) (k B t : Nat)

noncomputable def rejected : ℝ :=
  (Measure.pi fun _ : Fin t ↦ law (Wide.draws S m q h) (uniform n)).real
    {ω | Training.Panel.pass q k B
      (fun i ↦ front k (Learning.Joint.run k G f A (ω i) false)) = false}

theorem rejected_eq :
    rejected G S f A k B t = Training.Panel.probability G S f (restrictPlayer k A) k B t := by
  simp only [rejected,Training.Panel.probability,single]

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q)

noncomputable def frequency (B : Nat → Nat) (d : Nat) : Amount :=
  Randomize.avg (count r) fun j ↦ Cap.amount q fun z k ↦
    rejected (protocol S hh m q z) (S.S z) (f z) (X j z) k (B z)
      (Training.Panel.draws m q (Training.Panel.double B) d z)

def Rare : Prop :=
  ∃ i, ∀ d, UniformSmall (magnitude (frequency hh S f r X (Filtered.VCD.budget i) d))

variable (Y : Training.Panel.Players P bits m q)

theorem frequency_eq
    (run : ∀ a j z, Y a j z = restrictPlayer a (X j z)) (B : Nat → Nat) (d : Nat) :
    frequency hh S f r X B d = Training.Panel.window hh S.K S.e S.S f r Y B d := by
  funext z k
  apply congrArg Lottery.Retry.mean
  funext j
  simp only [Training.Panel.failure,Cap.amount,run,rejected_eq,protocol]

theorem rare_iff (run : ∀ a j z, Y a j z = restrictPlayer a (X j z)) :
    Rare hh S f r X ↔ Training.Panel.RareWindow hh S.K S.e S.S f r Y := by
  simp only [Rare,Training.Panel.RareWindow,frequency_eq hh S f r X Y run]

def RawRare (q : Nat → Nat) (A : Original P bits m σ r) :=
  Rare (q := q) hh S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q A j z)

def FlexRare (T : Tagged P bits m q σ r) :=
  Rare hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (flexPlayer T)

end Proofs.BeeKEM.Security.Live.Phase.Private.Window.Last
