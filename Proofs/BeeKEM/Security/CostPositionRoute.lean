module

public import Proofs.BeeKEM.Security.CostPositionRead
public import Proofs.BeeKEM.Security.PositionProbe

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Selected

open IdealSecret Controller

variable {U Ω S R T : Type} {P : Suite} {n i : Nat}

inductive Route (n : Nat) (R : Type) where
  | ordinary (reply : Reply n R)
  | localRead (e : Nat) (reply : Reply n R)
  | refuse (e : Nat)
  | exchange (e : Nat) (real : Bits n)

namespace Route

def touch : Route n R → Option Nat
  | .ordinary _ => none
  | .localRead e _ | .refuse e | .exchange e _ => some e

def calls : Route n R → Nat
  | .exchange .. => 1
  | _ => 0

def resume (sent : Bool) (answer : Bits n → Bits n) : Route n R → Option (Bool × Reply n R)
  | .ordinary y | .localRead _ y => some (sent, y)
  | .refuse _ => none
  | .exchange _ real => some (true, .inr (some (answer real)))

theorem local_only (d : Route n R) (sent : Bool) (a b : Bits n → Bits n)
    (h : d.calls = 0) : d.resume sent a = d.resume sent b := by
  cases d <;> first | rfl | contradiction

end Route

def route (i : Nat) (t : Nat → Bits n) (sent : Bool) (e : Nat) :
    Request U → Reply n R → Route n R
  | .challenge _ _, .inr (some y) =>
    if sent = false ∧ e = i then .exchange e y
    else .localRead e (.inr (some (if e < i then t e else y)))
  | .reveal _ _, .inr (some y) =>
    if sent = false ∧ e = i then .refuse e else .localRead e (.inr (some y))
  | _, y => .ordinary y

theorem calls_target (i : Nat) (t : Nat → Bits n) (sent : Bool) (e : Nat)
    (r : Request U) (y : Reply n R) (h : (route i t sent e r y).calls ≠ 0) :
    sent = false ∧ e = i ∧
    ∃ u c real, r = .challenge u c ∧ y = .inr (some real) ∧
      route i t sent e r y = .exchange i real := by
  unfold route at h ⊢
  split at h <;> try contradiction
  · split at h
    · rename_i hit
      exact ⟨hit.1, hit.2, _, _, _, rfl, rfl, by simp [hit.1, hit.2]⟩
    · contradiction
  · split at h <;> contradiction

theorem route_balance (i : Nat) (t : Nat → Bits n) (sent : Bool) (e : Nat)
    (r : Request U) (y : Reply n R) (answer : Bits n → Bits n) :
    let d := route i t sent e r y
    d.calls + sent.toNat = ((d.resume sent answer).map (fun z ↦ z.1.toNat)).getD 0 := by
  dsimp only [route]
  cases sent <;> by_cases h : e = i <;> split <;> simp [h, Route.calls, Route.resume]

def finish (i : Nat) (t : Nat → Bits n) (sent : Bool) (answer : Bits n → Bits n)
    (d : ReadTree (Bits n) T) : Option T :=
  if sent then some (d.eval (ReadTree.cut i t))
  else (d.probe i t).map (fun pair ↦ pair.2 (answer pair.1))

variable [DecidableEq U] {D : Controller U Ω S R P n}

theorem record_read (D : Controller U Ω S R P n) (k : Nat) (x : Ω) (s : State U S)
    (u : U) (c : Nat) :
    (D.plain k x s (.challenge u c)).reply = .inr (D.read s u c) ∧
    (D.plain k x s (.reveal u c)).reply = .inr (D.read s u c) := ⟨rfl, rfl⟩

theorem route_reading (D : Controller U Ω S R P n) (k : Nat) (x : Ω) (s : State U S)
    (r : Request U) (j i : Nat) (t : Nat → Bits n) (sent : Bool)
    (answer : Bits n → Bits n) (go : Reply n R → ReadTree (Bits n) T) :
    let a := D.plain k x s r
    finish i t sent answer (D.reading s r j a go) =
      ((route i t sent (a.op - 1) r a.reply).resume sent answer).bind
        (fun p ↦ finish i t p.1 answer (go p.2)) := by
  cases r with
  | challenge u c =>
    dsimp only
    rw [(record_read D k x s u c).1, Controller.reading]
    cases D.read s u c with
    | none => rfl
    | some y =>
      cases sent <;> simp only [route, finish, ReadTree.probe, ReadTree.eval, ReadTree.cut]
      all_goals split_ifs <;> simp_all [Route.resume]
  | reveal u c =>
    dsimp only
    rw [(record_read D k x s u c).2, Controller.reading]
    cases D.read s u c with
    | none => rfl
    | some y =>
      cases sent <;> simp only [route, finish, ReadTree.probe, ReadTree.eval]
      all_goals split_ifs <;> simp_all [Route.resume]
  | _ => rfl

variable {rank : S → Nat}

theorem route_consumed (num : D.Numbered rank) (k : Nat) (x : Ω) (s : State U S)
    (r : Request U) (i : Nat) (t : Nat → Bits n) (sent : Bool) {e : Nat}
    (read : (route i t sent ((D.plain k x s r).op - 1) r (D.plain k x s r).reply).touch =
      some e) :
    D.available s e ∧ ¬ D.available (D.plain k x s r).state e ∧ e + 1 < rank s.1 := by
  cases r with
  | challenge u c | reveal u c =>
    first | rw [(record_read D k x s u c).1] at read | rw [(record_read D k x s u c).2] at read
    cases h : D.read s u c with
    | none => rw [h] at read; contradiction
    | some y =>
      rw [h, route] at read
      split at read <;> cases read <;> exact num.consumed h
  | _ => contradiction

theorem exchange_valid (num : D.Numbered rank) (k : Nat) (x : Ω) (s : State U S)
    (r : Request U) (i : Nat) (t : Nat → Bits n) (sent : Bool)
    (call : (route i t sent ((D.plain k x s r).op - 1) r (D.plain k x s r).reply).calls ≠ 0) :
    let w := D.sample s.1
    sent = false ∧ (D.plain k x s r).op = i + 1 ∧ i + 1 ∈ w.seen ∧
      ∃ u c real, r = .challenge u c ∧ (u,c) ∉ s.2 ∧ D.index s.1 u c = some (i + 1) ∧
        D.read s u c = some real ∧
        ((w.net.historical w.seen (i + 1)).secret w.keys).map D.encode = some real := by
  obtain ⟨pre, pos, u, c, real, rfl, hit, _⟩ := calls_target _ _ _ _ _ _ call
  rw [(record_read D k x s u c).1] at hit
  have read := Sum.inr.inj hit
  obtain ⟨j, mem, idx, eq⟩ := Controller.read_historical read
  change (D.index s.1 u c).getD 0 - 1 = i at pos
  simp only [idx, Option.getD_some] at pos
  have posj := (num.present _ j mem).1
  have same : j = i + 1 := by omega
  subst j
  have op : (D.plain k x s (.challenge u c)).op = i + 1 := by
    change (D.index s.1 u c).getD 0 = _
    rw [idx]; rfl
  exact ⟨pre, op, mem, u, c, real, rfl, (Controller.read_iff.mp read).1, idx, read, eq⟩

end Proofs.BeeKEM.Security.Cost.Selected
