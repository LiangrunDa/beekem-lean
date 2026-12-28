module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive.Individual (selective)
namespace Machine

open Cost (Tick)

variable (r : Nat) (pick : U → Tick Bool)

def schedule : List U → Tick (List (Request U) × List (Request U))
  | [] => ⟨([],[]), 1⟩
  | x :: xs =>
    let selected := pick x
    let rest := schedule xs
    let moves := if selected.value then steps x r ++ rest.value.1 else rest.value.1
    let requests := if selected.value then .compromise x :: rest.value.2 else rest.value.2
    ⟨(moves, requests), selected.steps + rest.steps + 2*r + 8⟩

def build (us : List U) : Tick (List (Request U)) :=
  let parts := schedule r pick us
  ⟨parts.value.1 ++ parts.value.2, parts.steps + parts.value.1.length + 2⟩

theorem schedule_value (us : List U) :
    let leak := fun x ↦ (pick x).value
    (schedule r pick us).value =
      (Adaptive.Individual.moves (selective r leak).times us, expose (us.filter leak)) := by
  induction us with
  | nil => rfl
  | cons x xs ih =>
    cases choice : (pick x).value <;>
      simp only [schedule, ih, choice, Bool.false_eq_true, ↓reduceIte, Adaptive.Individual.moves,
        List.flatMap_cons, Adaptive.Individual.Plan.times, selective, Fin.val_last, Fin.val_zero,
        steps, List.replicate_zero, List.nil_append, expose, List.filter_cons, List.map_cons]

theorem build_value (us : List U) :
    (build r pick us).value = Adaptive.Individual.finish us (selective r (fun x ↦ (pick x).value)) := by
  simp only [build, schedule_value]
  rfl

def batchPrice (size r v : Nat) := size * (v + 2*r + 8) + 1

theorem schedule_bound (us : List U) {v : Nat} (limited : ∀ x, (pick x).steps ≤ v) :
    (schedule r pick us).steps ≤ batchPrice us.length r v ∧
    (schedule r pick us).value.1.length ≤ us.length * r := by
  induction us with
  | nil => simp [schedule, batchPrice]
  | cons x xs ih =>
    have cell := limited x
    obtain ⟨cost, len⟩ := ih
    unfold batchPrice at cost ⊢
    simp only [List.length_cons, Nat.succ_mul xs.length, schedule]
    refine ⟨by omega, ?_⟩
    split
    · rw [List.length_append, steps, List.length_replicate]
      omega
    · omega

def buildPrice (size r v : Nat) := batchPrice size r v + size*r + 2

theorem build_bound (us : List U) {v : Nat} (limited : ∀ x, (pick x).steps ≤ v) :
    (build r pick us).steps ≤ buildPrice us.length r v := by
  obtain ⟨cost, len⟩ := schedule_bound r pick us limited
  exact Nat.add_le_add_right (Nat.add_le_add cost len) 2

theorem build_poly {m r v : Nat → Nat} (pm : PolyBound m) (pr : PolyBound r) (pv : PolyBound v) :
    PolyBound (fun z ↦ buildPrice (m z) (r z) (v z)) :=
  (((pm.mul ((pv.add ((PolyBound.const 2).mul pr)).add (PolyBound.const 8))).add
    (PolyBound.const 1)).add (pm.mul pr)).add (PolyBound.const 2)

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
