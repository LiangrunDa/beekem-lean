module

public import Proofs.BeeKEM.Security.SelectLevelsReserveReached

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}
variable {α : Type} [Policy U α]

open Collect (Bag learn cached charge)

def price (v u : Nat) := u + u + charge v v + v + 24

theorem price_poly {v u : Nat → Nat} (pv : PolyBound v) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (v z) (u z)) :=
  (((pu.add pu).add ((Cost.scan_poly pv (Cost.scan_poly pv (PolyBound.const 32))).add
    (PolyBound.const 60))).add pv).add (PolyBound.const 24)

variable {fill : P.SK} {c : α} {Q : Nat} {base : Bag P} {C : Actor U (Response U P n) σ}

theorem within_cost (orig : C.Within q u) (queries : base.length + Q ≤ v) (win : k ≤ v) :
    (machine fill c k C q base).Within Q (price v u) := by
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
  have cap := len.trans ((Nat.add_le_add_left lt.le _).trans queries)
  have scan : charge k st.keys.length ≤ charge v v :=
    Nat.add_le_add_right (Cost.scan_mono win (Cost.scan_mono cap le_rfl)) 60
  simp only [machine,price]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
