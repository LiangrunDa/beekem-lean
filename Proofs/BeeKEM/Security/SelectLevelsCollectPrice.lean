module

public import Proofs.BeeKEM.Security.SelectLevelsCollectReached

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

def price (v u : Nat) := u + u + charge v v + v + 24

theorem price_poly {v u : Nat → Nat} (pv : PolyBound v) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (v z) (u z)) :=
  (((pu.add pu).add ((Cost.scan_poly pv (Cost.scan_poly pv (PolyBound.const 32))).add
    (PolyBound.const 60))).add pv).add (PolyBound.const 24)

variable {fill : P.SK} {c Q : Nat} {C : Actor U (Response U P n) σ}

theorem within_cost (orig : C.Within q u) (queries : Q ≤ v) (win : k ≤ v) :
    (machine fill c k C q).Within Q (price v u) := by
  constructor
  · intro y
    have bound := orig.boot y
    simp only [machine,price]
    omega
  · intro i st seen _
    obtain ⟨j,prior,len,_⟩ := reached seen
    have bound := orig.move _ _ prior (by omega)
    simp only [machine,price]
    omega
  intro i st r seen lt _ y
  obtain ⟨_,_,_,len⟩ := reached seen
  obtain ⟨paid,bound⟩ := billed orig seen y
  have cap := len.trans (lt.le.trans queries)
  have scan : charge k st.keys.length ≤ charge v v :=
    Nat.add_le_add_right (Cost.scan_mono win (Cost.scan_mono cap le_rfl)) 60
  simp only [machine,price]
  omega

def slot (le : q ≤ Q) : Slot q ↪ Slot Q := Fin.castLEEmb (Nat.succ_le_succ le)

def tagged (fill : P.SK) (c k : Nat) (le : q ≤ Q) (T : Actor.Tagged P m n q σ) :
    Actor.Tagged P m n Q (State (User m) P σ) :=
  fun ids ↦
    let a := T (ids ∘ slot le)
    ⟨machine fill c k a.value (q+1),a.steps+(q+1)+8⟩

theorem select (fill : P.SK) (c k : Nat) (le : q ≤ Q) (T : Actor.Tagged P m n q σ)
    (room : 2*(q+1) ≤ Q+1) (ids : Slot Q → P.PK) :
    Actor.select (tagged fill c k le T) ids =
      Veil.limit (Narrow.top _ k) (collect fill c (Actor.select T (ids ∘ slot le))) :=
  realizes _ _ _ _ _ _ room

theorem fits {T : Actor.Tagged P m n q σ} (orig : Actor.Fits T u)
    (le : q ≤ Q) (queries : Q+1 ≤ v) (win : k ≤ v) :
    Actor.Fits (tagged fill c k le T) (price v u) := by
  intro ids
  obtain ⟨s,t⟩ := orig (ids ∘ slot le)
  refine ⟨?_,within_cost t queries win⟩
  change (T (ids ∘ slot le)).steps+(q+1)+8 ≤ _
  unfold price
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
