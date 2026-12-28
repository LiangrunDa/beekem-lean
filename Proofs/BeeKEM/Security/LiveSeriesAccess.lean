module

public import Proofs.BeeKEM.Security.LiveSeriesWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series

variable {P : Suite} {Ω : Type} {n q k m : Nat} {u : Bool} {tail : Fork.Tail P n}
    {I : Public.Inputs Bool P} {leaf : Bool → Nat → P.PK}

def Guard (k : Nat) (u : Bool) (m : Nat) (s : Option (Public.Group Bool P)) :
    Request Bool → Prop
  | .compromise x => ∀ g, s = some g → Access k u m g x
  | _ => True

def Checks (I : Public.Inputs Bool P) (k : Nat) (u : Bool) (m : Nat)
    (s : Public.State Bool P) : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => True
  | .ask r next => Guard k u m s.1 r ∧ ∀ y, Checks I k u m (I.plain k s r).state (next y)

def Permits (I : Public.Inputs Bool P) (k : Nat) (u : Bool) (m : Nat)
    (tail : Fork.Tail P n) : Prop :=
  ∀ h, Checks I k u m (some (Pair.joined I), ∅) (tail h)

variable {s : Public.State Bool P} {r : Request Bool}

theorem Active.openAt (h : Active I.initial leaf s.1) (ok : AllowOpen r)
    (guard : Guard k u m s.1 r) (lim : Public.boundary s.1 ≤ q) :
    I.OpenAt k (fun p ↦ roots I.initial leaf p ∧ p.op ≤ q)
      (Available I.initial leaf q u m) s.1 r := by
  have valid := (Active.admits_open (s := s) k h ok).bounded lim
  cases r with
  | compromise x =>
    obtain ⟨g, here, ready⟩ := h
    rw [here] at lim ⊢
    exact fun _ mem ↦ ready.available (guard g here) (lim.trans (Nat.le_succ q)) mem
  | _ => exact valid

theorem follows_access (fresh : Generated I leaf) (start : Active I.initial leaf s.1)
    {a : Strategy Bool (Pair.Response P n)} (ok : AdmissibleOpen a)
    (checked : Checks I k u m s a) {remaining : Nat} (limit : a.Within remaining)
    (room : Public.boundary s.1 + remaining ≤ q+1) :
    I.FollowsOpen k (fun p ↦ roots I.initial leaf p ∧ p.op ≤ q)
      (Available I.initial leaf q u m) s a := by
  induction a generalizing s remaining with
  | stop => trivial
  | ask r _ ih =>
    cases remaining with
    | zero => contradiction
    | succ _ =>
      have growth := I.plain_growth k s r
      exact ⟨Active.openAt (s := s) start ok.1 checked.1 (by omega),
        fun y ↦ ih y (Active.step_open fresh k start ok.1) (ok.2 y) (checked.2 y)
          (limit y) (by omega)⟩

theorem checked_open (fresh : Generated I leaf) (ok : PolicyOpen tail)
    (queries : Game.QueryBound (player tail) q) (permit : Permits I k u m tail) :
    I.OpenMulti k (player tail) (fun p ↦ roots I.initial leaf p ∧ p.op ≤ q)
      (Available I.initial leaf q u m) := by
  refine ⟨trivial, fun a ↦ ⟨trivial, fun b ↦ ⟨trivial, fun c ↦ ?_⟩⟩⟩
  simp only [Pair.create_step, Pair.add_step, Pair.deliver_step]
  have limit := queries (.inl (.ready I.initial))
  rcases q with _ | _ | _ | q
  · exact False.elim limit
  · exact False.elim (limit a)
  · exact False.elim (limit a b)
  · apply follows_access fresh ⟨_, rfl, joined I leaf⟩ (ok _) (permit _) (limit a b c)
    change 2 + q ≤ q + 3 + 1
    omega

theorem access_bounded (D : Data Bool Ω P n) (ω : Ω) (k : Nat) (u : Bool) (m : Nat)
    (ok : PolicyOpen tail) (queries : Game.QueryBound (player tail) q)
    (permit : Permits (D.publicInputs ω) k u m tail) :
    (D.publicInputs ω).OpenMulti k (player tail)
      (fun p ↦ roots (D.initial ω) (personal D ω) p ∧ p.op ≤ q)
      (Available (D.initial ω) (personal D ω) q u m) :=
  checked_open (generated D ω) ok queries permit

end Proofs.BeeKEM.Security.Live.Series
