import Proofs.BeeKEM.Security.VisibleRouteSecurity
import Proofs.BeeKEM.PPT.Frontier.RecordSparse
import Proofs.BeeKEM.PPT.Frontier.HeightGuardMain

/-!
A one-way comparison of the **player** classes. The second part keeps the old
static menu explicitly. No computational realization of a Tick choice is assumed.
-/

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Audit

open Live Live.Wide Live.Wide.Select Levels
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Levels.Family Levels.Family.Disclosure.Reads

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem raw_fast (a : Machine.Program) (ch : Channel P bits m) (q r : ℕ → ℕ) :
    RawFast q (Machine.raw a ch r) := by
  refine ⟨⟨_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩,_,PolyBound.const 1,?_⟩
  intro z i
  exact Actor.within_of_steps _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

theorem tagged_fast (a : Machine.Program) (ch : Channel P bits m) (W : Wire P)
    (q r : ℕ → ℕ) : FlexFast (Machine.tagged a ch W q r) := by
  refine ⟨⟨_,PolyBound.const 1,fun _ _ ↦ le_rfl⟩,_,PolyBound.const 1,?_⟩
  intro z i ids
  exact ⟨le_rfl,Actor.within_of_steps _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)⟩

variable {hh : ∀ z, 0 < h z} {reveal : Bool}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem menu_flex (p : Inputs S W m q r) (ok : S.Fast)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
    (sec : WithRegistration S q reveal
      (ByRequest.Static.flex (bounded p.size.members) (bounded p.size.queries) S))
    {σ : ℕ → Type} {T : Tagged P bits m q σ r} (client : FlexClient (channel S W m) W T) :
    FlexSecure hh S T := by
  apply (Machine.all_flex_iff S W q r hh p.size.members).mp _ _ client
  intro a
  exact (HeightGuard.iff_ki room small p).mpr
    (ByRequest.Static.flex_ki (bounded p.size.members) (bounded p.size.queries)
      room ok sec (bounded p.size.privateBits) (tagged_fast a _ _ _ _))

theorem menu_raw (p : Inputs S W m q r) (ok : S.Fast)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
    (sec : WithRegistration S q reveal
      (ByRequest.Static.raw (bounded p.size.members) (bounded p.size.queries) S))
    (out : ∀ J : ByRequest.Static.RawRun P bits (bounded p.size.members) (bounded p.size.queries),
      Oracle.RandomBits.Unary.Root S.S S.T q S.e
        (ByRequest.Static.root (bounded p.size.members) (bounded p.size.queries) S J))
    {σ : ℕ → Type} {A : Phase.Private.Original P bits m σ r}
    (client : RawClient (channel S W m) q A) : RawSecure hh S A q := by
  apply (Machine.all_raw_iff S W q r hh p.size.members).mp _ _ client
  intro a
  have ki := ByRequest.Static.raw_ki (hh := hh) (bounded p.size.members) (bounded p.size.queries)
    room ok sec out (bounded p.size.privateBits) (raw_fast a (channel S W m) q r)
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have rel := HeightGuard.raw S hh (Machine.raw a (channel S W m) r)
    (bounded p.size.members) (bounded p.size.queries) room small
  exact ⟨ki,rel,Phase.Private.raw_score S hh _ ki rel⟩

/-- For the old menu only its additional coincidence test is discharged here. -/
theorem menu_remaining (p : Inputs S W m q r) (hk : HKR S W)
    {ι : Type*} (F : ι → Oracle.Paper.Menu P) :
    WithRegistration S q reveal F ↔ Oracle.Paper.Menu.Core S q reveal F := by
  rw [withRegistration_iff (bounded p.size.secret)]
  exact ⟨And.left, fun core ↦ ⟨core,Records.active_sparse p hk⟩⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Audit
