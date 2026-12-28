module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayFollow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

variable {A : Strategy (User m) (Response (User m) P n)}
    {g : Veil.Cache (User m) P} {p : Rule (User m)} {l : Collect.Bag P}
    {x : User m} {e : Nat}

theorem filtered (F : EndFilter.Test (User m)) (y : Observe.State (User m)) :
    Follows a (EndFilter.gate F y a) := by
  induction a generalizing y with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [EndFilter.gate]
    exact .ask (fun _ ↦ rfl) (fun _ _ h ↦ h) id (fun u ↦ ih u _)

theorem limited (Z : Veil.Plan (User m)) (d : Nat) :
    Follows A (Veil.cap Z d A) := by
  induction A generalizing d with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [Veil.cap]
    exact .ask (fun _ ↦ rfl) (fun _ _ h ↦ h) (Veil.trim Z d r) (fun _ ↦ ih _ _)

theorem extended (fill : P.SK) (k : Nat) (y : Response (User m) P n) :
    Follows A (Redact.extend fill k y g A) := by
  induction A generalizing g with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [Redact.extend]
    exact .ask (fun _ ↦ rfl) (fun _ _ h ↦ h) (Redact.rebuild fill k y g r) (fun _ ↦ ih _)

theorem sent (z : Option (User m)) (w : ViewState (User m)) (r : Request (User m)) :
    advance w (send z r) = advance w r := by
  cases r with
  | compromise x =>
    rw [send,Veil.send]
    split
    · exact idle w x
    rfl
  | _ => rfl

theorem original (z : Option (User m)) (eq : send z r = .challenge x e) :
    r = .challenge x e := by
  cases r with
  | compromise x => rw [send,Veil.send] at eq; split at eq <;> contradiction
  | _ => exact eq

theorem routed (z : Option (User m)) : Follows A (route p z g A) := by
  induction A generalizing z g with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [route]
    exact .ask (fun w ↦ sent z w r) (fun _ _ eq ↦ original z eq) (answer z g r)
      (fun _ ↦ ih _ _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
