module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

variable {L : Nat} {C : Fin L → Gather.Roster m}

structure Choice (P : Suite) (n m L : Nat) (σ : Type) where
  which : Fin L
  turns : Nat
  decisions : Decisions P n m σ

variable (C : Fin L → Gather.Roster m) (pick : Tick (Choice P n m L σ))

def allowed (d u : Nat) : Prop :=
  pick.steps ≤ u ∧ pick.value.decisions.Fits u ∧
    capacity (C pick.value.which).guests.length (pick.value.turns+1) ≤ d

def emit : Tick (Actor.Code P m n (Cursor m σ)) :=
  let who := C pick.value.which
  let t := text who.founder who.guests pick.value.turns
  let v := load pick.value.decisions t
  ⟨v.value,pick.steps+v.steps+6⟩

def fee (d u : Nat) := u + loadBound d + 6 + price u

theorem fee_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ fee (q z+1) (u z)) :=
  ((pu.add (load_poly pq)).add (PolyBound.const 6)).add (price_poly pu)

variable {C pick}

theorem allowed.steps (ok : allowed C pick d u) :
    (emit C pick).steps ≤ fee d u := by
  have paid := load_steps pick.value.decisions (C pick.value.which).founder ok.2.2
  exact (Nat.add_le_add_right (Nat.add_le_add ok.1 paid) 6).trans (Nat.le_add_right _ _)

theorem allowed.within (ok : allowed C pick d u) :
    (emit C pick).value.Within d (fee d u) := by
  simp only [emit,loaded]
  have h := Adaptive.within pick.value.decisions
    (text (C pick.value.which).founder (C pick.value.which).guests pick.value.turns) ok.2.1 d
  have le : price u ≤ fee d u := Nat.le_add_left _ _
  exact ⟨fun y ↦ (h.boot y).trans le,fun j s z lim ↦ (h.move j s z lim).trans le,
    fun j s r z lim m y ↦ (h.resume j s r z lim m y).trans le⟩

theorem allowed.follows (ok : allowed C pick d u) :
    Follows C ((emit C pick).value.player d) :=
  legal pick.value.decisions C pick.value.which ok.2.2

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
