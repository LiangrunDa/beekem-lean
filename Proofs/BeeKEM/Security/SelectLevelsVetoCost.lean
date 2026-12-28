module

public import Proofs.BeeKEM.Security.SelectLevelsVetoLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Y W : Type} {d j k u v : Nat}

variable {C : Actor U Y σ} {p : Check U Y σ} {keep : Bool}

def Paid (C : Actor U Y σ) (p : Check U Y σ) (q u : Nat) : Prop :=
  ∀ d s, C.Reached d s → d < q → ∀ r, (C.move s).value = .inr r →
    ∀ y, (p s r y).steps ≤ u

theorem reached {t : Bool × σ} (seen : (machine C p keep).Reached d t)
    (on : (keep && !t.1) = false) : C.Reached d t.2 := by
  induction seen with
  | start y => exact .start y
  | @after i s r _ go y ih =>
    rcases s with ⟨clean,s⟩
    obtain ⟨yes,req⟩ := live go
    rw [next,req,test] at on ⊢
    have prev := ih yes
    cases keep <;> cases h : (p s r y).value <;>
      simp only [h,step,Bool.true_and,Bool.false_and,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_true,ite_false] at on ⊢ <;>
      first | contradiction | exact .after prev req y

def price (u v : Nat) := u+u+v+16

theorem price_poly {u v : Nat → Nat} (pu : PolyBound u) (pv : PolyBound v) :
    PolyBound (fun z ↦ price (u z) (v z)) :=
  ((pu.add pu).add pv).add (PolyBound.const 16)

theorem within (orig : C.Within q u) (paid : Paid C p q v) :
    (machine C p keep).Within q (price u v) := by
  constructor
  · intro y
    have bound := orig.boot y
    simp only [machine,price]
    omega
  · intro i t seen le
    cases h : keep && !t.1 with
    | true =>
      simp only [machine,h,ite_true,price]
      omega
    | false =>
      have bound := orig.move _ _ (reached seen h) le
      simp only [machine,h,Bool.false_eq_true,ite_false,price]
      omega
  rintro i ⟨clean,s⟩ r seen lt go y
  obtain ⟨on,req⟩ := live go
  have prev := reached seen on
  have a := orig.move i s prev lt.le
  have b := paid i s prev lt r req y
  have z := orig.resume i s r prev lt req y
  simp only [machine,req,test,price]
  omega

theorem fits {T : Actor.Tagged P m n q σ} {p : Check (User m) (Response (User m) P n) σ}
    (orig : Actor.Fits T u) (paid : ∀ ids, Paid (T ids).value p (q+1) v) :
    Actor.Fits (tagged p keep T) (price u v) := by
  intro ids
  obtain ⟨bound,ok⟩ := orig ids
  refine ⟨?_,within ok (paid ids)⟩
  change (T ids).steps+3 ≤ _
  unfold price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
