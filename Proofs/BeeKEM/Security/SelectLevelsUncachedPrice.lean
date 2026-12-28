module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

variable {fill : P.SK} {c b : Nat} {C : Actor U (Response U P n) σ}

def price (v u : Nat) := u + u + charge (v+v*v+v+v+v) + 48

theorem price_poly {v u : Nat → Nat} (pv : PolyBound v) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (v z) (u z)) := by
  have l := (((pv.add (pv.mul pv)).add pv).add pv).add pv
  exact ((pu.add pu).add (Cost.scan_poly l (Cost.scan_poly l (PolyBound.const 48)))).add
    (PolyBound.const 48)

theorem within (orig : C.Within q u) (queries : q ≤ v) (cut : c ≤ v) (win : k ≤ v) (quota : b ≤ v) :
    (machine fill c k b C).Within q (price v u) := by
  constructor
  · intro y
    have bound := orig.boot y
    simp only [machine,price]
    omega
  · intro i st seen ge
    have bound := orig.move i _ (reached seen).1 ge
    simp only [machine,price]
    omega
  intro i st req seen lt ask y
  obtain ⟨old,len,room⟩ := reached seen
  have cap := room.trans (Nat.mul_le_mul (lt.le.trans queries) win)
  have l := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (len.trans (lt.le.trans queries)) cap) cut) win) quota
  have scan : charge (st.1.1.length + st.1.2.length + c + k + b) ≤ charge (v+v*v+v+v+v) :=
    Cost.scan_mono l (Cost.scan_mono l le_rfl)
  have bound := orig.resume i _ req old lt ask (pair fill c k b st.1 y (C.move st.2).value).2
  have t := orig.move i _ old lt.le
  simp only [machine,price]
  omega

def tagged (fill : P.SK) (c k b : Nat) (T : Actor.Tagged P m n q σ) :=
  fun ids ↦ Tick.mk (machine fill c k b (T ids).value) ((T ids).steps+5)

theorem select (fill : P.SK) (c k b : Nat) (T : Actor.Tagged P m n q σ) (ids : Slot q → P.PK) :
    Actor.select (tagged fill c k b T) ids = player fill c k b (Actor.select T ids) :=
  code _ _ _ _ _ _

theorem fits {T : Actor.Tagged P m n q σ} (orig : Actor.Fits T u)
    (queries : q+1 ≤ v) (cut : c ≤ v) (win : k ≤ v) (quota : b ≤ v) :
    Actor.Fits (tagged fill c k b T) (price v u) := by
  intro ids
  obtain ⟨s,t⟩ := orig ids
  refine ⟨?_,within t queries cut win quota⟩
  change (T ids).steps+5 ≤ _
  unfold price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
