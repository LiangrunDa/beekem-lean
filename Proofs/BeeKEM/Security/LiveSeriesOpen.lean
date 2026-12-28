module

public import Proofs.BeeKEM.Security.LiveSeriesTrace
public import Proofs.BeeKEM.Security.LiveOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite} {n q k : Nat} {Ω : Type}

def AllowOpen : Request Bool → Prop
  | .compromise _ => True
  | r => Allowed r

def AdmissibleOpen : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => True
  | .ask r next => AllowOpen r ∧ ∀ z, AdmissibleOpen (next z)

def PolicyOpen (tail : Fork.Tail P n) : Prop := ∀ h, AdmissibleOpen (tail h)

theorem Admissible.open_of {a : Strategy Bool (Pair.Response P n)} (ok : Admissible a) :
    AdmissibleOpen a := by
  induction a with
  | stop => trivial
  | ask r _ ih =>
    refine ⟨?_, fun y ↦ ih y (ok.2 y)⟩
    cases r with
    | compromise => trivial
    | _ => exact ok.1

theorem Policy.open_of {tail : Fork.Tail P n} (ok : Policy tail) : PolicyOpen tail :=
  fun h ↦ (ok h).open_of

variable {I : Public.Inputs Bool P} {leaf : Bool → Nat → P.PK}
    {s : Public.State Bool P} {r : Request Bool} {tail : Fork.Tail P n}

theorem Active.step_open (fresh : Generated I leaf) (k : Nat)
    (h : Active I.initial leaf s.1) (ok : AllowOpen r) :
    Active I.initial leaf (I.plain k s r).state.1 := by
  cases r with
  | compromise => exact h
  | _ => exact Active.step fresh k h ok

theorem Active.admits_open (k : Nat) (h : Active I.initial leaf s.1) (ok : AllowOpen r) :
    I.OpenAt k (roots I.initial leaf) (fun _ _ ↦ True) s.1 r := by
  cases r with
  | compromise => exact fun _ _ ↦ trivial
  | _ =>
    simp only [Public.Inputs.OpenAt, AllowOpen] at ok ⊢
    exact Active.admits (s := s) h ok

theorem follows_open (fresh : Generated I leaf) (k : Nat)
    (start : Active I.initial leaf s.1) {a : Strategy Bool (Pair.Response P n)}
    (ok : AdmissibleOpen a) :
    I.FollowsOpen k (roots I.initial leaf) (fun _ _ ↦ True) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r _ ih =>
    exact ⟨Active.admits_open (s := s) k start ok.1,
      fun y ↦ ih y (Active.step_open fresh k start ok.1) (ok.2 y)⟩

theorem open_multi (k : Nat) (fresh : Generated I leaf) (ok : PolicyOpen tail) :
    I.OpenMulti k (player tail) (roots I.initial leaf) (fun _ _ ↦ True) := by
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ?_⟩⟩⟩
  simp only [Pair.create_step, Pair.add_step, Pair.deliver_step]
  exact follows_open fresh k ⟨_, rfl, joined I leaf⟩ (ok _)

theorem open_real_bounded (D : Data Bool Ω P n) (ω : Ω) (k : Nat)
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) q) :
    (D.publicInputs ω).OpenMulti k (player tail)
      (fun p ↦ roots (D.initial ω) (personal D ω) p ∧ p.op ≤ q) (fun _ _ ↦ True) :=
  (open_multi k (generated D ω) ok).bounded queries

def Available (initial : Bool → P.PK) (leaf : Bool → Nat → P.PK)
    (q : Nat) (u : Bool) (m : Nat) (x : Bool) (p : P.PK) : Prop :=
  (x = u ∧ p = initial x) ∨
    ∃ j, 2 ≤ j ∧ j ≤ q ∧ (if x = u then j ≠ m else m ≤ j) ∧ p = leaf x j

end Proofs.BeeKEM.Security.Live.Series
