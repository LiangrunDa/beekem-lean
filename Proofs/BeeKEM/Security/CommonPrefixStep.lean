module

public import Proofs.BeeKEM.Security.CommonPrefixProcessor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

namespace Stock

variable (a : Stock P m q h) (hh : 0 < h) (fill : P.SK) (g : MapKey P n)

def ready (k : Nat) : Option (Public.Group (User m) P) → Request (User m) → Bool
  | s, .compromise u =>
    ((a.processor hh fill).retained s k u).all (known a.wallet)
  | some b, .update u => !((b.tree u).key u).isSome || a.present b.rank
  | _, _ => true

def accepts (r : Request (User m)) (ans : Public.Frame (User m) P) : Bool :=
  match ans.reply with
  | .inr (some p) =>
    match r with
    | .challenge .. => false
    | _ => a.present p.op
  | _ => true

def permits (k : Nat) (s : Public.State (User m) P) (r : Request (User m)) : Bool :=
  a.ready hh fill k s.1 r && a.accepts r ((a.processor hh fill).plain k s r)

abbrev Answer (P : Suite) (n m : Nat) :=
  Public.State (User m) P × Controller.Reply n (Reply (User m) P)

def send (k : Nat) (s : Public.State (User m) P) (r : Request (User m)) : Answer P n m :=
  let ans := (a.processor hh fill).plain k s r
  (ans.state, (Public.respond (a.output hh fill g) ans).reply)

end Stock

variable (mark : User m → Bool) {d : Nat} (hh : 0 < h) (fill : P.SK)
    {K : Keys P} {x : Draw P m q h} {g : MapKey P n}
    {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}

def actual (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k j : Nat)
    (s : Public.State (User m) P) (r : Request (User m)) : Stock.Answer P n m :=
  let ans := (D.publicInputs x).plain k s r
  (ans.state, Public.responseAt (fun p ↦ f x p.op (D.rootOutput x p)) t w j r ans)

theorem needs (e : P.SK ↪ Bits n) (v : Wide.Valid K x) (k : Nat)
    (s : Option (Public.Group (User m) P)) (r : Request (User m))
    (ok : (real mark d x).ready hh fill k s r = true) :
    ((real mark d x).processor hh fill).Needs
      ((generate m q h hh K e).publicInputs x) k s r := by
  cases r with
  | compromise u =>
    exact disclose mark d x v fill (((real mark d x).processor hh fill).retained s k u) ok
  | create u xs => cases s <;> cases xs <;> first | rfl | trivial
  | add => cases s <;> simp [Public.Inputs.Needs, Stock.processor, real,
      Data.publicInputs, generate]
  | update u =>
    cases s with
    | none => trivial
    | some b =>
      intro key
      have yes : (real mark d x).present b.rank = true := by
        simpa [Stock.ready, key] using ok
      exact patch_eq mark hh fill e u b.rank (b.tree u) yes v
  | _ => cases s <;> trivial

theorem same_response (matchKey : Matches g e f) (v : Wide.Valid K x)
    (t : Nat → Bits n) (w : Nat → Bool) (j : Nat) (r : Request (User m))
    (ans : Public.Frame (User m) P)
    (ok : (real mark d x).accepts r ans = true) :
    (Public.respond ((real mark d x).output hh fill g) ans).reply =
      Public.responseAt (fun p ↦ f x p.op ((generate m q h hh K e).rootOutput x p)) t w j r ans := by
  cases eq : ans.reply with
  | inl => simp [Public.respond, Public.responseAt, eq]
  | inr y =>
    cases y with
    | none => simp [Public.respond, Public.responseAt, eq]
    | some p =>
      cases r <;> simp only [Stock.accepts, eq] at ok
      all_goals first | contradiction | simp [Public.respond, Public.responseAt, eq,
        output_eq mark hh fill matchKey p ok v]

theorem same_send (matchKey : Matches g e f) (v : Wide.Valid K x)
    (t : Nat → Bits n) (w : Nat → Bool) (k j : Nat)
    (s : Public.State (User m) P) (r : Request (User m))
    (ok : (real mark d x).permits hh fill k s r = true) :
    (real mark d x).send hh fill g k s r =
      actual (generate m q h hh K e) f x t w k j s r := by
  obtain ⟨allowed,pass⟩ := Bool.and_eq_true_iff.mp ok
  have same := Public.Inputs.plain_eq _ _ (s := s) (needs mark hh fill e v k s.1 r allowed)
  simp only [Stock.send, actual, ← same]
  exact Prod.ext rfl (same_response mark hh fill matchKey v t w j r _ pass)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
