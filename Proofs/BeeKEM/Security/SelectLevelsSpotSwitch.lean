module

public import Proofs.BeeKEM.Security.SelectLevelsSweepAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby.Deck

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Select.Meter (Classifier)
open Mixed (Seed)

variable {L : Nat} (C : Deck m q h L) (hh : 0 < h) (k R : Nat) (i : Slot q)
    (test : Transcript (User m) → Tick Bool) (b : Bool)

def switched : Groups m q (L+1) :=
  ⟨fun j t ↦ if b && (test t).value then (C.groups hh k R i).part j t else 0,
    (C.groups hh k R i).profile⟩

theorem switched_deep (r : Fin (L+1)) :
    h ≤ ((C.switched hh k R i test b).profile r).keep i := C.deep hh k R i r

def switchCode : Classifier (C.switched hh k R i test b).part where
  run j t :=
    let flag := test t
    if b && flag.value then
      let row := (C.classifier hh k R i).run j t
      ⟨row.value,flag.steps + row.steps + 3⟩
    else ⟨0,flag.steps + 3⟩
  correct j t := by
    simp only [switched]
    split
    · exact (C.classifier hh k R i).correct j t
    rfl

theorem switch_within {u : Nat}
    (bound : ∀ t : Transcript (User m), t.log.length ≤ q+1 → ViewBound t.log (q+1) →
      (test t).steps ≤ u) :
    (C.switchCode hh k R i test b).Within (u + (fee q (count m q h) L + 4) + 3) := by
  intro j t len views
  have first := bound t len views
  have second := C.within hh k R i j t len views
  simp only [switchCode]
  split
  · exact Nat.add_le_add_right (Nat.add_le_add first second) _
  exact Nat.add_le_add_right (first.trans (Nat.le_add_right ..)) _

def excluded {W : Nat} (ref : Fin W → Seed m q h) (k R : Nat) (i : Slot q)
    (test : Transcript (User m) → Tick Bool) (b : Bool) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ ((b && (test t).value) = true ∧ Near ref k R i t) ∧
    ¬ (Profile.entire m q).OutsideWallet t.log k

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby.Deck
