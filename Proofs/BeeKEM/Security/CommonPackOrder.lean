module

public import Proofs.BeeKEM.Security.CommonPackProgress

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Search

open IdealSecret SingleChallenge

variable {X V : Type} {P : Suite} {n m q h k L M B : Nat}

theorem recover_at (R : Search X P n m q h L B) (j : Slot q) (b : Bool)
    (r : Fin L) (v : Input P n m q h) (rank : X → Nat)
    (bound : ∀ x, rank x < R.steps)
    (uses : ∀ x (a : X → Bool), (∀ y, rank y < rank x → a y = R.code r y) →
      R.next j b (R.group j b r) v a x = R.code r x) :
    R.guess j b (R.group j b r) v R.steps = R.code r := by
  have atTime (t : Nat) : ∀ x, rank x < t →
      R.guess j b (R.group j b r) v t x = R.code r x := by
    induction t with
    | zero => exact fun _ lt ↦ (Nat.not_lt_zero _ lt).elim
    | succ t ih =>
      intro x lt
      rw [guess]
      exact uses x _ fun y hy ↦ ih y (hy.trans_le (Nat.le_of_lt_succ lt))
  exact funext fun x ↦ atTime _ x (bound x)

namespace Rule

abbrev Rank (X : Type) (m q B : Nat) :=
  Slot q → Bool → Fin B → Transcript (User m) → X → Nat

abbrev View (X V : Type) (m q B : Nat) :=
  Slot q → Bool → Fin B → X → Nat → Transcript (User m) → V

variable (D : Rule X m q B)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) {k : Nat}
    (A : Derived.Tagged P n m q) (pad : Bits n)
    (R : Search X P n m q h L B) (J : Design m q k L M)
    (rank : Rank X m q B) (view : View X V m q B)

def Named : Prop :=
  ∀ j b r t, J.choose t r = true → D.output j b (R.group j b r) t = R.code r

def Earlier (j : Slot q) (b : Bool) (r : Fin L) (t : Transcript (User m))
    (x : X) (a : X → Bool) : Prop :=
  let order := rank j b (R.group j b r) t
  ∀ y, order y < order x → a y = R.code r y

def Ordered : Prop :=
  ∀ j b r v, active J hh g fill A pad j b r v = true →
    let i := R.group j b r
    let t := transcript (J.mask r) hh g fill k A pad j b v
    ∀ x, rank j b i t x < R.steps ∧ ∀ a, Earlier R rank j b r t x a →
      D.step hh g fill k A pad j b i v a x = D.output j b i t x

theorem complete_ordered (code : R.Correct)
    (updates : R.next = D.step hh g fill k A pad)
    (named : D.Named R J) (uses : D.Ordered hh g fill A pad R J rank) :
    Complete R.decoder (active J hh g fill A pad) := by
  intro j b r v yes
  let t := transcript (J.mask r) hh g fill k A pad j b v
  have eq : D.output j b (R.group j b r) t = R.code r :=
    named j b r t (active_chosen J hh g fill A pad j b r v yes)
  have win := uses j b r v yes
  have recover := R.recover_at j b r v (rank j b (R.group j b r) t)
    (fun x ↦ (win x).1) (fun x a same ↦ by
      rw [updates,(win x).2 a same,eq])
  change R.gather j b (R.group j b r) (R.guess j b (R.group j b r) v R.steps) = some r
  rw [recover,code j b r]

def Through : Prop :=
  ∀ j b r v, active J hh g fill A pad j b r v = true →
    let i := R.group j b r
    let t := transcript (J.mask r) hh g fill k A pad j b v
    ∀ x, rank j b i t x < R.steps ∧ ∀ a, Earlier R rank j b r t x a →
      let u := transcript (D.mask j b i a) hh g fill k A pad j b v
      view j b i x (rank j b i t x) u = view j b i x (rank j b i t x) t

def ReadsView : Prop :=
  ∀ j b r t, J.choose t r = true →
    let i := R.group j b r
    ∀ x u, view j b i x (rank j b i t x) u = view j b i x (rank j b i t x) t →
      D.output j b i u x = D.output j b i t x

theorem ordered_of_view (read : D.ReadsView R J rank view)
    (agree : D.Through hh g fill A pad R J rank view) :
    D.Ordered hh g fill A pad R J rank := by
  intro j b r v hit i t x
  obtain ⟨lt,ok⟩ := agree j b r v hit x
  exact ⟨lt,fun a before ↦
    read j b r _ (active_chosen J hh g fill A pad j b r v hit) x _ (ok a before)⟩

theorem complete_view (code : R.Correct)
    (updates : R.next = D.step hh g fill k A pad) (named : D.Named R J)
    (read : D.ReadsView R J rank view)
    (agree : D.Through hh g fill A pad R J rank view) :
    Complete R.decoder (active J hh g fill A pad) :=
  D.complete_ordered hh g fill A pad R J rank code updates named
    (D.ordered_of_view hh g fill A pad R J rank view read agree)

def logView (X : Type) (m q B : Nat) : View X (List (Query (User m))) m q B :=
  fun _ _ _ _ d t ↦ t.log.take d

end Rule
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Search
