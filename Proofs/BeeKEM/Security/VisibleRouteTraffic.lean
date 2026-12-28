module

public import Proofs.BeeKEM.Security.VisibleRouteSecure
public import Proofs.BeeKEM.Security.VisibleRouteData

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Oracle
open Phase.Private.Window
open FrontierBound (empty_mass risk)
open Transfer.Supported.UniformTests.Certificates.Local

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

def light {M Q : Nat} (d : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  Q ≤ 8 ∨ (Frontier.edits t).card ≤ 2 ∨
    (t.log.countP Frontier.delivery ≤ 1 ∧ ¬ Frontier.laterInvite t) ∨
    (TracePlan.LocalPeers i t ∧ ¬ Frontier.laterInvite t ∧
      2 * (Frontier.audience t).card + 1 ≤ d)

def check (Q : Nat) {M : Nat} (d k : Nat) (t : Transcript (User M)) :=
  ∀ i : Slot Q, Screen.Accept k i.val t → light d i t

theorem check_project {M Q : Nat} (t : Transcript (User M)) :
    check Q d k (VisibleRoute.project t) ↔ check Q d k t := by
  simp only [check,light,VisibleRoute.screen,VisibleRoute.project_edits,
    VisibleRoute.project_deliveries,VisibleRoute.project_invite,VisibleRoute.project_peers,
    VisibleRoute.project_audience]

theorem light.safe {M Q H : Nat} {p : 0 < H} {i : Slot Q} {t : Transcript (User M)}
    (low : light d i t) (run : Replay.RealLog Q p k t) (hit : Screen.Accept k i.val t)
    (vis : TracePlan.Visible t) (d₀ : 3 ≤ d) : ¬ Frontier.difficult p d k i t := by
  rintro ⟨long,extra,bad⟩
  have common : TracePlan.LocalPeers i t ∧ ¬ Frontier.laterInvite t ∧
      2 * (Frontier.audience t).card + 1 ≤ d := by
    rcases low with short|few|⟨one,no⟩|rest
    · exact (Nat.not_succ_le_self 8 (long.trans short)).elim
    · exact (Nat.not_succ_le_self 2 (extra.1.trans few)).elim
    · have small := (Frontier.count_audience t).trans one
      exact ⟨(Frontier.serial run hit.2.2 one).localPeers,no,by omega⟩
    exact rest
  obtain ⟨peers,back,small⟩ := common
  rcases bad with (⟨_,missed⟩|⟨invite,_⟩)|⟨_,high,_⟩
  · exact missed peers
  · exact back invite
  exact high.not_ge (Frontier.small_audience run hit peers vis small)

theorem outside {t y : Transcript (User (m z))} (d₀ : 3 ≤ d)
    (run : Replay.RealLog (q z) (Varying.positive q z) k y) (eq : y = VisibleRoute.project t)
    (good : check (q z) d k t) : ¬ risk m q d z k y := by
  subst y
  rintro ⟨_,i,hit,bad⟩
  exact ((check_project t).mpr good i hit).safe run hit (VisibleRoute.visible t) d₀ bad

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)
    (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr ph small

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_checked (ready : FlexFast T) (stable : VisibleRoute.FlexStable T) (d₀ : 3 ≤ d)
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T j.val z (Derived.tags x))
          k bit ω
        check (q z) d k t) : FlexSecure hh S T := by
  apply flex_stable pm pq room ok pr ph small sec ready stable d₀
  apply empty_mass
  intro z k pos cap
  apply Many.flex_zero (VisibleRoute.flex T)
  intro j bit ω
  refine outside d₀ ?_ ?_ (good z k pos cap j bit ω)
  · exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer (VisibleRoute.flex T) j.val z (Derived.tags x))
      (fun x ↦ Actor.tagged_limit (fix (VisibleRoute.flex T) j.val) z (Derived.tags x)) k bit ω
  simp only [VisibleRoute.flex_player,VisibleRoute.endpoint,stable.eq]

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_checked (ready : RawFast q A) (stable : VisibleRoute.RawStable q A) (d₀ : 3 ≤ d)
    (good : ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ (j : Fin (Phase.Private.count r z)) bit ω,
        let t := Endpoint.run (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
          Data.unchanged (fun _ ↦ rawPlayer q A j.val z) k bit ω
        check (q z) d k t) : RawSecure hh S A q := by
  apply raw_stable pm pq room ok pr ph small sec out ready stable d₀
  apply empty_mass
  intro z k pos cap
  apply Many.raw_zero (VisibleRoute.raw A) q
  intro j bit ω
  refine outside d₀ ?_ ?_ (good z k pos cap j bit ω)
  · exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q (VisibleRoute.raw A) j.val z)
      (fun _ ↦ Actor.originals_limit q (fix (VisibleRoute.raw A) j.val) z) k bit ω
  simp only [VisibleRoute.raw_player,VisibleRoute.endpoint,stable.eq]

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
