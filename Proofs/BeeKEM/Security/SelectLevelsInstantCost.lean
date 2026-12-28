module

public import Proofs.BeeKEM.Security.SelectLevelsInstantActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Reserve (Policy skip)

variable {p : Rule U} {C : Actor U (Response U P n) σ}

def price (q u : Nat) := u+u+Cost.scanBound q 12+72

theorem price_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (u z)) :=
  ((pu.add pu).add (Cost.scan_poly pq (PolyBound.const 12))).add (PolyBound.const 72)

theorem within (old : C.Within q u) :
    (machine p C q).Within q (price q u) := by
  constructor
  · intro y
    have h := old.boot y
    simp only [price,machine]
    omega
  · intro i st seen lt
    have h := old.move _ _ (reached seen) lt
    simp only [price,machine]
    omega
  intro i st r seen lt go y
  obtain ⟨_,sent,_⟩ := sent go
  have h := old.move _ _ (reached seen) lt.le
  have g := old.resume _ _ _ (reached seen) lt sent (pair p st.1 st.2.1 y (C.move st.2.2).value).2.2
  simp only [price,machine]
  omega

def fee (q u : Nat) :=
  price q (Redact.price 1 (EndFilter.price q u (Cost.checkBound q q)))

theorem fee_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ fee (q z) (u z)) :=
  price_poly pq (Redact.price_poly (PolyBound.const 1)
    (EndFilter.price_poly pq pu (Cost.check_poly pq pq)))

theorem compiled_cost {fill : P.SK} (old : C.Within q u) :
    (compiled p C fill q).Within q (fee q u) :=
  within (Redact.within
    (EndFilter.within old fun _ len views ↦ Cost.check_steps len views) le_rfl)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant
