module

public import Proofs.BeeKEM.PPT.Frontier.RankFinal
public import Proofs.BeeKEM.Security.VisibleRouteSecretValue
public import Proofs.BeeKEM.Security.VisibleRouteTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

namespace HistoryClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement Levels.Family ClientView
open Inspect (qTag qWho qTarget qSeen)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z : Nat} {A : Type} {enc : A ↪ Word}

open VisibleRoute.Prefix (index)
open TrimClient (memory info nextInfo space)

variable {D : Suite} {N : Nat} {τ : Type}
    (j : Nat) (fill : D.SK) (k : Nat)
    (C : Actor (User M) (Response (User M) D N) τ)
    (s : Board M D N τ) (y : Response (User M) D N)

def yes (M : Nat) : EndFilter.Test (User M) := fun _ ↦ ⟨true,1⟩

private theorem unchanged {Y : Type} (o : Observe.State (User M)) (w : Strategy (User M) Y) :
    EndFilter.gate (yes M) o w = w := by
  induction w generalizing o with
  | stop b => simp [EndFilter.gate,EndFilter.judge,yes]
  | ask _ _ ih => simp only [EndFilter.gate,ih]

def actor : Actor (User M) (Response (User M) D N) (Board M D N τ) :=
  VisibleRoute.Prefix.machine j (EndFilter.machine (yes M) (Redact.machine fill k C))

theorem player (u : Nat) :
    (actor j fill k C).player u =
      VisibleRoute.Prefix.run j (Redact.overlay fill k (C.player u)) := by
  rw [actor,VisibleRoute.Prefix.realizes,EndFilter.realizes,Redact.code]
  exact congrArg (VisibleRoute.Prefix.run j) (funext fun _ ↦ unchanged _ _)

theorem actor_boot :
    ((actor j fill k C).boot y).value = (0,none,Observe.start,y,none,(C.boot y).value) := rfl

theorem actor_move :
    ((actor j fill k C).move s).value =
      (C.move s.2.2.2.2.2).value.map id (VisibleRoute.Prefix.send j s.1 s.2.1) := by
  simp only [actor,VisibleRoute.Prefix.machine,EndFilter.machine,Redact.machine]
  cases (C.move s.2.2.2.2.2).value <;> simp [EndFilter.output,yes]

theorem requested {j : Nat} {fill : D.SK} {k : Nat}
    {C : Actor (User M) (Response (User M) D N) τ} {s : Board M D N τ}
    {r : Request (User M)} (go : ((actor j fill k C).move s).value = .inr r) :
    ∃ t, (C.move s.2.2.2.2.2).value = .inr t := by
  rw [actor_move] at go
  cases action : (C.move s.2.2.2.2.2).value with
  | inl => simp [action] at go
  | inr t => exact ⟨t,rfl⟩

theorem actor_resume (req : Request (User M)) (go : (C.move s.2.2.2.2.2).value = .inr req) :
    ((actor j fill k C).resume s y).value =
      let ans := VisibleRoute.Prefix.answer j s.1 s.2.1 req y
      (s.1+1, Veil.record s.2.1 (VisibleRoute.Prefix.send j s.1 s.2.1 req) y,
        (Observe.step s.2.2.1 req).value, s.2.2.2.1, Veil.record s.2.2.2.2.1 req ans,
        (C.resume s.2.2.2.2.2 (Redact.rebuild fill k s.2.2.2.1 s.2.2.2.2.1 req ans)).value) := by
  simp only [actor,VisibleRoute.Prefix.machine,EndFilter.machine,Redact.machine,go]
  rfl

def plan (j d : Nat) (g : Veil.Cache (User M) D) (l : Nat) : Veil.Plan (User M) :=
  fun _ x ↦ ⟨if index d x < j ∨ VisibleRoute.lit (Veil.blank g x) = true then l+1 else 0,1⟩

theorem send_eq (j d : Nat) (g : Veil.Cache (User M) D) (l : Nat) (r : Request (User M)) :
    Veil.send (plan j d g l) d r = VisibleRoute.Prefix.send j d g r := by
  cases r with
  | compromise x =>
    by_cases prior : index d x < j <;>
      cases lit : VisibleRoute.lit (Veil.blank g x) <;>
      simp [Veil.send,plan,VisibleRoute.Prefix.send,VisibleRoute.send,prior,lit]
  | _ => rfl

end HistoryClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
