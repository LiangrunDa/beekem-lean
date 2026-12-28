module

public import Proofs.BeeKEM.Security.CommonMassPlayer
public import Proofs.BeeKEM.Security.CommonCostFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Track

open Cost (Tick)
open Meter.Actor (Tagged select DerivedCode originals tagged RawPrice FlexPrice)

section One

variable {U R σ : Type} {q p : Nat} (A : Meter.Actor U R σ)

def move (s : Nat × σ) : Tick (Bool ⊕ Request U) :=
  if s.1 = 0 then ⟨.inl true,2⟩ else
    let x := A.move s.2
    ⟨x.value.map (fun _ ↦ true) id,x.steps+4⟩

def wrap (q : Nat) : Meter.Actor U R (Nat × σ) where
  boot y :=
    let x := A.boot y
    ⟨(q,x.value),x.steps+2⟩
  move := move A
  resume s y :=
    let x := A.resume s.2 y
    ⟨(s.1-1,x.value),x.steps+3⟩

theorem compile (q d : Nat) (a : σ) :
    (wrap A q).compile d (d,a) = Mass.acceptAll (A.compile d a) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [Meter.Actor.compile,Meter.Actor.compile]
    simp only [wrap,move,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at ih ⊢
    cases (A.move a).value <;> simp only [Mass.acceptAll,ih] <;> rfl

theorem track (q : Nat) : (wrap A q).player q = Mass.track (A.player q) :=
  funext fun _ ↦ compile A q q _

theorem request {s : Nat × σ} {r : Request U}
    (asked : (move A s).value = .inr r) : (A.move s.2).value = .inr r := by
  simp only [move] at asked
  split at asked
  · contradiction
  · cases eq : (A.move s.2).value with
    | inl => simp [eq] at asked
    | inr u => simpa [eq] using asked

theorem reached {d : Nat} {s : Nat × σ} (go : (wrap A q).Reached d s) :
    A.Reached d s.2 := by
  induction go with
  | start y => exact .start y
  | after _ act y ih => exact .after ih (request A act) y

theorem within (price : A.Within q p) : (wrap A q).Within q (p+4) where
  boot y := Nat.add_le_add (price.boot y) (by decide : 2 ≤ 4)
  move d s go room := by
    simp only [wrap,move]
    split
    · change 2 ≤ p+4
      omega
    · exact Nat.add_le_add_right (price.move d s.2 (reached A go) room) 4
  resume d s r go room act y :=
    Nat.add_le_add (price.resume d s.2 r (reached A go) room (request A act) y) (by decide : 3 ≤ 4)

end One

section Labels

variable {P : Suite} {m n q p : Nat} {σ : Type} (A : Tagged P m n q σ)

def labels : Tagged P m n q (Nat × σ) := fun ids ↦
  let x := A ids
  ⟨wrap x.value (q+1),x.steps+2⟩

theorem tracked : select (labels A) = Mass.tracked (select A) :=
  funext fun ids ↦ track (A ids).value _

theorem fits (price : Meter.Actor.Fits A p) : Meter.Actor.Fits (labels A) (p+4) :=
  fun ids ↦ ⟨Nat.add_le_add (price ids).1 (by decide : 2 ≤ 4),within _ (price ids).2⟩

end Labels

section Family

variable {P : Nat → Suite} {m n q p : Nat → Nat} {σ : Nat → Type}

def original (q : Nat → Nat) (A : Meter.Actor.Original P n m σ) :
    Meter.Actor.Original P n m (fun z ↦ Nat × σ z) :=
  fun z ↦ wrap (A z) (q z+1)

def derived (A : DerivedCode P n m q σ) : DerivedCode P n m q (fun z ↦ Nat × σ z) :=
  fun z ↦ labels (A z)

theorem original_eq (q : Nat → Nat) (A : Meter.Actor.Original P n m σ) :
    originals q (original q A) = fun z ↦ Mass.track (originals q A z) :=
  funext fun _ ↦ track _ _

theorem derived_eq (A : DerivedCode P n m q σ) :
    tagged (derived A) = fun z ↦ Mass.tracked (tagged A z) :=
  funext fun _ ↦ tracked _

theorem rawPrice {A : Meter.Actor.Original P n m σ} (price : RawPrice q p A) :
    RawPrice q (fun z ↦ p z + 4) (original q A) := fun z ↦ within _ (price z)

theorem flexPrice {A : DerivedCode P n m q σ} (price : FlexPrice p A) :
    FlexPrice (fun z ↦ p z + 4) (derived A) := fun z ↦ fits _ (price z)

end Family

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Track
