module

public import Proofs.BeeKEM.Security.CommonPackMask
public import Proofs.BeeKEM.Security.CommonPackReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Search

open IdealSecret SingleChallenge

variable {X : Type} {P : Suite} {n m q h k L M B : Nat}

structure Rule (X : Type) (m q B : Nat) where
  mask : Slot q → Bool → Fin B → (X → Bool) → Mask m q
  output : Slot q → Bool → Fin B → Transcript (User m) → X → Bool

namespace Rule

variable (D : Rule X m q B)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def step : Step X P n m q h B :=
  fun j b i v a ↦ D.output j b i (transcript (D.mask j b i a) hh g fill k A pad j b v)

variable (R : Search X P n m q h L B) (J : Design m q k L M)

def Matches : Prop :=
  ∀ j b r, D.mask j b (R.group j b r) (R.code r) = J.mask r

def Reads : Prop :=
  ∀ j b r t, (J.mask r).row j = true → Game.Accept k true t → J.ok t = true →
    J.choose t r = true → D.output j b (R.group j b r) t = R.code r

theorem correct_step (layout : D.Matches k R J) (read : D.Reads k R J)
    (j : Slot q) (b : Bool) (r : Fin L) (v : Input P n m q h)
    (yes : active J hh g fill A pad j b r v = true) :
    D.step hh g fill k A pad j b (R.group j b r) v (R.code r) = R.code r := by
  obtain ⟨on,score,ok,take⟩ := (active_iff J hh g fill A pad j b r v).mp yes
  rw [step,layout j b r]
  exact read j b r _ on score ok take

variable (order : Order X P n m q h B)

def Stable : Prop :=
  ∀ j b r v, active J hh g fill A pad j b r v = true →
    let i := R.group j b r
    ∀ x (a : X → Bool), (∀ y, order j b i v y < order j b i v x → a y = R.code r y) →
      D.step hh g fill k A pad j b i v a x =
        D.step hh g fill k A pad j b i v (R.code r) x

theorem progress (layout : D.Matches k R J) (read : D.Reads k R J)
    (updates : R.next = D.step hh g fill k A pad)
    (bound : ∀ j b r v, active J hh g fill A pad j b r v = true → ∀ x,
      order j b (R.group j b r) v x < R.steps)
    (uses : D.Stable hh g fill k A pad R J order) :
    R.Progress (active J hh g fill A pad) order := by
  intro j b r v hit x
  refine ⟨bound j b r v hit x,?_⟩
  intro a eq
  rw [updates,uses j b r v hit x a eq,
    D.correct_step hh g fill k A pad R J layout read j b r v hit]

theorem complete (code : R.Correct)
    (layout : D.Matches k R J) (read : D.Reads k R J)
    (updates : R.next = D.step hh g fill k A pad)
    (bound : ∀ j b r v, active J hh g fill A pad j b r v = true → ∀ x,
      order j b (R.group j b r) v x < R.steps)
    (uses : D.Stable hh g fill k A pad R J order) :
    Complete R.decoder (active J hh g fill A pad) :=
  R.complete _ order code
    (D.progress hh g fill k A pad R J order layout read updates bound uses)

end Rule
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Search
