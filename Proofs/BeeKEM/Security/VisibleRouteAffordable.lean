module

public import Proofs.BeeKEM.Security.VisibleRouteSchedule
public import Proofs.BeeKEM.Security.FrontierSilent
public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyAll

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

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast) (pr : PolyBound r)
include pm pq room ok pr

variable {L : Nat → Nat}

def paid (q : Nat → Nat) (z k L : Nat) {M : Nat} (t : Transcript (User M)) :=
  ∀ i : Slot (q z), Screen.Accept k i.val t →
    Cuts.Full (Varying.positive q z) k i t ∧ Cuts.price (Varying.positive q z) k i t ≤ L

omit pm pq room ok pr in
theorem paid.free {t : Transcript (User (m z))} (yes : paid q z k (L z) t) :
    ¬ Many.someSlot (CountTests.residual m q L) z k t := by
  rintro ⟨i,hit,bad⟩
  obtain ⟨full,low⟩ := yes i hit
  rcases bad with failed|high
  · exact failed.2 full
  exact high.2.2.2.not_ge low

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_paid (pL : PolyBound L) (w : Pinned.Schedule q) (ready : FlexFast T)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x))
        (w.win z) bit ω
      paid q z (w.win z) (L z) t) :
    Negligible fun z ↦ flexKI S hh T z (w.win z) := by
  have pass := ByRequest.Static.flex_prices (hh := hh) pm pq room ok pL sec
  obtain ⟨_,tiny,le⟩ := pass.loss pm pq ok.bits pr ready
  refine tiny.mono fun z ↦ ?_
  have bound := le z _ (w.pos z) (w.cap z)
  rw [ByRequest.Static.event_eq,Many.flex_zero T (fun j bit ω ↦ (good z j bit ω).free),
    add_zero] at bound
  exact bound

theorem flex_silent (w : Pinned.Schedule q) (ready : FlexFast T)
    (none : ∀ z j tags, NeverCompromise (flexPlayer T j z tags)) :
    Negligible fun z ↦ flexKI S hh T z (w.win z) := by
  apply flex_paid pm pq room ok pr sec (PolyBound.const 1) w ready
  intro z j bit ω t i hit
  have run := Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix T j.val) z (Derived.tags x)) (w.win z) bit ω
  obtain ⟨full,one⟩ := Frontier.silent run hit (Common.no_snapshot
    (((generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)).derived
      (Derived.transform (S.enc z) (S.decode z))).game)
    (none z j.val (Derived.tags ω.1)) (w.win z) (fun _ ↦ bit) ω)
  exact ⟨full,one.le⟩

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_paid (pL : PolyBound L) (w : Pinned.Schedule q) (ready : RawFast q A)
    (good : ∀ z (j : Fin (Phase.Private.count r z)) bit ω,
      let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
        Data.unchanged (fun _ ↦ rawPlayer q A j.val z)
        (w.win z) bit ω
      paid q z (w.win z) (L z) t) :
    Negligible fun z ↦ rawKI S hh A q z (w.win z) := by
  have pass := ByRequest.Static.raw_prices (hh := hh) pm pq room ok pL sec out
  obtain ⟨_,tiny,le⟩ := pass.loss pm pq ok.bits pr ready
  refine tiny.mono fun z ↦ ?_
  have bound := le z _ (w.pos z) (w.cap z)
  rw [ByRequest.Static.event_eq,Many.raw_zero A q (fun j bit ω ↦ (good z j bit ω).free),
    add_zero] at bound
  exact bound

theorem raw_silent (w : Pinned.Schedule q) (ready : RawFast q A)
    (none : ∀ z j, NeverCompromise (rawPlayer q A j z)) :
    Negligible fun z ↦ rawKI S hh A q z (w.win z) := by
  apply raw_paid pm pq room ok pr sec out (PolyBound.const 1) w ready
  intro z j bit ω t i hit
  have run := Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ rawPlayer q A j.val z)
    (fun _ ↦ Actor.originals_limit q (fix A j.val) z) (w.win z) bit ω
  obtain ⟨full,one⟩ := Frontier.silent run hit (Common.no_snapshot
    (((generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)).derived
      Data.unchanged).game)
    (none z j.val) (w.win z) (fun _ ↦ bit) ω)
  exact ⟨full,one.le⟩

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
