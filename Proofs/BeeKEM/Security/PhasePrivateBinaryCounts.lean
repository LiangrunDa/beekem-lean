module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryMain
public import Proofs.BeeKEM.Security.PhasePrivateIdealDiagonal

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

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

open Window.Extra (join unpack width)
open Training.Panel
open Training.Meter (Bounded records)
open Learning.Meter (TraceCode)
open Cost (Tick ViewBound)
open HeldOut (Trace)

variable {w t : Nat → Nat}

open Private.Ideal.DiagonalTest (Counts Timed value test)
open Lottery.AddressSampler (finite)

section General

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (Y : Training.Panel.Players P bits m q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (D : Nat → DrawCode r σ)
    (V : ∀ a j, TraceCode (records (samples hh S f Y a j)))

theorem measured (i d z k : Nat) :
    miss hh S f r Y i d z k =
      Tally.portion (fun s ↦
        (test D (fun a j ↦ filtered (V a j)) (S.T.positive m q h) i d z k s).value) := by
  let w := S.T.width m q h
  let φ := Prod.map (S.T.draws m q h z) id ∘ ticket (bits z) (w z) (q z+1)
  have law : MeasurePreserving φ (finite (Fin (widthOf bits q w z)))
      (Contact.draw (S.S z) (bits z) (m z) (q z) (h z)) :=
    ((S.law.exact m q h S.independent z).prod (MeasurePreserving.id _)).comp
      (finite_ticket _ _ _)
  rw [Private.portion_prod]
  apply congrArg mean
  funext j
  rw [failure,Cap.amount,Diagonal.chance_eq law]
  apply congrArg Tally.portion
  funext s
  rw [value]
  rfl

theorem counts_iff :
    Counts D (fun a j ↦ filtered (V a j)) (S.T.positive m q h) ↔ Adequate hh S f r Y := by
  simp only [Counts,Adequate,Accuracy,Residual.magnitude,measured hh S f r Y D V,
    Filtered.Risk.numeric _ (Private.Ideal.DiagonalTest.pos r bits m q (S.T.positive m q h) _ _ _)]
  constructor
  · intro yes d
    obtain ⟨i,l,ok⟩ := yes d
    refine ⟨i,l,fun z hz k hk ↦ ?_⟩
    have eq : (fun s ↦ (test D (fun a j ↦ filtered (V a j))
        (S.T.positive m q h) i d z k s).value) =
        fun s ↦ (test D (fun a j ↦ filtered (V a j))
          (S.T.positive m q h) i d z (cap (q z+1) k) s).value := by
      funext s
      simp only [value,cap,min_assoc,min_self]
    rw [eq]
    exact ok z hz _ (cap_pos _ hk) (cap_le _ _)
  intro yes d
  obtain ⟨i,l,ok⟩ := yes d
  exact ⟨i,l,fun z hz k hk _ ↦ ok z hz k hk⟩

end General

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    (hh : ∀ z, 0 < h z) (S : Setup P bits) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

def RawCounts (b : Bool) : Prop :=
  Counts (raw b q A) (fun a j ↦ filtered (rawCode hh S room (raw b q A) a j))
    (S.T.positive m q h)

def FlexCounts (b : Bool) : Prop :=
  Counts (flex b T) (fun a j ↦ filtered (flexCode hh S room (flex b T) a j))
    (S.T.positive m q h)

variable (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include ok pm pq ph

theorem raw_timed (active : RawFast q A) (b : Bool) (i d : Nat) :
    Timed (raw b q A) (fun a j ↦ filtered (rawCode hh S room (raw b q A) a j))
      (S.T.positive m q h) i d := by
  let U := raw b q A
  have ready := raw_ready q b A pq active
  obtain ⟨u,pu,fee⟩ := ready.fixed
  refine Private.Ideal.DiagonalTest.fast _ _ _ pm pq ready.1 (filtered_bounded ?_) i d
  exact Training.Meter.simulate_uniform hh S.fill (fun z ↦ plain (S.e z)) S.pad
    (fun j ↦ Lottery.Audit.original q (fix (U (Nat.unpair j).1) (Nat.unpair j).2))
    (S.T.program m q h)
    (fun z ↦ Learning.Meter.every_valid (S.consistent z) (S.law.exact m q h S.independent z))
    room (fun z ↦ plain_matches (S.e z)) ok.bits pm pq ph
    ((S.fast ok).program pm pq ph)
    ⟨u,pu,fun j ↦ Lottery.Audit.original_price (fee (Nat.unpair j).1 (Nat.unpair j).2)⟩

theorem flex_timed (active : FlexFast T) (b : Bool) (i d : Nat) :
    Timed (flex b T) (fun a j ↦ filtered (flexCode hh S room (flex b T) a j))
      (S.T.positive m q h) i d := by
  let U := flex b T
  have ready := flex_ready q b T pq active
  obtain ⟨u,pu,fee⟩ := ready.fixed
  refine Private.Ideal.DiagonalTest.fast _ _ _ pm pq ready.1 (filtered_bounded ?_) i d
  exact Training.Meter.simulate_uniform hh S.fill (fun z ↦ derived (S.enc z)) S.pad
    (fun j ↦ fix (U (Nat.unpair j).1) (Nat.unpair j).2) (S.T.program m q h)
    (fun z ↦ Learning.Meter.every_valid (S.consistent z) (S.law.exact m q h S.independent z))
    room (fun z ↦ derived_matches (S.enc z) (S.parse z)) ok.bits pm pq ph
    ((S.fast ok).program pm pq ph) ⟨u,pu,fun j ↦ fee (Nat.unpair j).1 (Nat.unpair j).2⟩

omit ok pm pq ph

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_counts_iff (b : Bool) :
    RawCounts hh S room A b ↔ Scores (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun j z _ ↦ rawPlayer q A j z) b := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [scores_iff (Y := rawRows (raw b q A) q)
    (run := fun a j z ↦ funext fun _ ↦ fixed_raw q b A a j z)]
  exact counts_iff _ _ _ _ _ _ (rawCode hh S room (raw b q A))

theorem flex_counts_iff (b : Bool) :
    FlexCounts hh S room T b ↔ Scores hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      r (flexPlayer T) b := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [scores_iff (Y := flexRows (flex b T))
    (run := fun a j z ↦ funext fun t ↦ fixed_flex q b T a j z t)]
  exact counts_iff _ _ _ _ _ _ (flexCode hh S room (flex b T))

variable {unit : Nat → Nat} (pr : PolyBound r) (pu : PolyBound unit)
    (correct : Negligible S.error)

include ok pm pq ph pr pu correct

theorem raw_counts (active : RawFast q A)
    (games : ∀ b i d, RawAt hh S room (raw b q A) unit i d)
    (test : ∀ b, RawCounts hh S room A b) : RawSecure hh S A q :=
  raw_main hh S room A ok pm pq ph pr pu correct active games
    (fun b ↦ (raw_counts_iff hh S room A b).mp (test b))

theorem flex_counts (active : FlexFast T)
    (games : ∀ b i d, FlexAt hh S room (flex b T) unit i d)
    (test : ∀ b, FlexCounts hh S room T b) : FlexSecure hh S T :=
  flex_main hh S room T ok pm pq ph pr pu correct active games
    (fun b ↦ (flex_counts_iff hh S room T b).mp (test b))

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
