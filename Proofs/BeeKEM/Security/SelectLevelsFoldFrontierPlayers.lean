module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace FrontierBound

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

open TracePlan

def witnessed {M Q : Nat} (i : Slot Q) (t : Transcript (User M)) :=
  ∀ b, Sum.inl b ∈ roster i t → ∀ s, Query.compromise b s ∈ t.log →
    (ctou t.dag t.log s).Nonempty

theorem witnessed_iff {M Q : Nat} {i : Slot Q} {t : Transcript (User M)} :
    witnessed i t ↔ ¬ Unseen i t := by
  constructor
  · rintro ok ⟨b,s,leak,on,dark⟩
    exact (ok b on s leak).ne_empty (Frontier.empty_iff.mpr dark)
  intro no b on s leak
  apply Set.ne_empty_iff_nonempty.mp
  exact fun empty ↦ no ⟨b,s,leak,on,Frontier.empty_iff.mp empty⟩

def simple {M Q : Nat} (d : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  Q ≤ 6 ∨ Q < 5 + t.log.countP Accounting.readOnly ∨ (Frontier.edits t).card ≤ 2 ∨
  SeesPeers i t ∧ ¬ Frontier.laterInvite t ∧ (members i t).card ≤ d+1

theorem simple.free {M Q : Nat} {i : Slot Q} {t : Transcript (User M)}
    (yes : simple d i t) : ¬ Frontier.extra d i t := by
  rintro ⟨many,hard,long,rest⟩
  rcases yes with short|low|few|⟨seen,old,width⟩
  · omega
  · omega
  · omega
  exact width.not_gt ((rest.resolve_left (not_not.mpr seen)).resolve_left old)

def check (q : Nat) {M : Nat} (d k : Nat) (t : Transcript (User M)) :=
  ∀ i : Slot q, Screen.Accept k i.val t → witnessed i t ∧ simple d i t

theorem passes {t : Transcript (User (m z))} (yes : check (q z) d k t) :
    ¬ exceptional m q d z k t ∧ ¬ cold m q z k t := by
  constructor
  · rintro ⟨_,i,hit,bad⟩
    exact (yes i hit).2.free bad
  rintro ⟨i,hit,bad⟩
  exact witnessed_iff.mp (yes i hit).1 bad

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open ByRequest.Static

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr ph small

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_checked (ready : FlexFast T) (d₀ : 3 ≤ d)
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x))
          k bit ω
        check (q z) d k t) : FlexSecure hh S T := by
  apply flex_secure pm pq room ok pr ph small sec ready d₀
  · exact empty_mass fun z k pos cap ↦ Many.flex_zero T fun j bit ω ↦
      (passes (m := m) (q := q) (z := z) (good z k pos cap j bit ω)).1
  exact empty_mass fun z k pos cap ↦ Many.flex_zero T fun j bit ω ↦
    (passes (m := m) (q := q) (z := z) (good z k pos cap j bit ω)).2

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_checked (ready : RawFast q A) (d₀ : 3 ≤ d)
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          Data.unchanged (fun _ ↦ rawPlayer q A j.val z) k bit ω
        check (q z) d k t) : RawSecure hh S A q := by
  apply raw_secure pm pq room ok pr ph small sec out ready d₀
  · exact empty_mass fun z k pos cap ↦ Many.raw_zero A q fun j bit ω ↦
      (passes (m := m) (q := q) (z := z) (good z k pos cap j bit ω)).1
  exact empty_mass fun z k pos cap ↦ Many.raw_zero A q fun j bit ω ↦
    (passes (m := m) (q := q) (z := z) (good z k pos cap j bit ω)).2

end

end FrontierBound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
