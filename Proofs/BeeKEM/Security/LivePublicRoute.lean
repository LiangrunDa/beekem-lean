module

public import Proofs.BeeKEM.Security.LivePublicRoot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U : Type} {P : Suite} {n : Nat} {T : Type}

namespace Inputs

variable [DecidableEq U] (I J : Inputs U P)

def Needs (k : Nat) : Option (Group U P) → Request U → Prop
  | s, .compromise u =>
    I.compromise u (I.retained s k u) = J.compromise u (J.retained s k u)
  | none, .create u [] => I.initial u = J.initial u
  | some g, .add u x =>
    ((g.tree u).key u).isSome && ((g.tree u).key x).isNone → I.initial x = J.initial x
  | some g, .update u =>
    ((g.tree u).key u).isSome = true →
      I.patch u g.rank (g.tree u) = J.patch u g.rank (g.tree u)
  | _, _ => True

theorem snapshot_eq {k : Nat} {s : Option (Group U P)} {u : U}
    (h : I.Needs J k s (.compromise u)) :
    I.snapshot s k u = J.snapshot s k u := by
  unfold snapshot
  congr 1

theorem process_eq {k : Nat} {s : Option (Group U P)} {r : Request U}
    (h : I.Needs J k s r) : I.process k s r = J.process k s r := by
  cases r with
  | compromise u => rw [process, process, I.snapshot_eq J h]
  | create u xs =>
    cases s with
    | some => cases xs <;> rfl
    | none =>
      cases xs with
      | cons => rfl
      | nil =>
        change I.initial u = J.initial u at h
        rw [process, process, h]
  | add u x | update u =>
    cases s with
    | none => rfl
    | some g =>
      rw [process, process]
      split
      · rename_i ok
        rw [h ok]
      · rfl
  | _ => cases s <;> rfl

theorem plain_eq {k : Nat} {s : State U P} {r : Request U}
    (h : I.Needs J k s.1 r) :
    I.plain k s r = J.plain k s r := by
  cases r with
  | challenge | reveal => rfl
  | _ => rw [plain, plain, I.process_eq J h] <;> simp

end Inputs

variable (i : Nat) (t : Nat → Bits n) (dummy z : Bits n) (out : Root U P → Bits n)

def move (passed : Bool) (r : Request U) (a : Frame U P) :
    Option (Bool × Controller.Reply n (Reply U P)) :=
  match a.reply with
  | .inl reply => some (passed, .inl reply)
  | .inr none => some (passed, .inr none)
  | .inr (some p) =>
    let e := p.op - 1
    if e = i ∧ passed = false then
      if r.cost = 1 then some (true, .inr (some z)) else none
    else
      let v := if r.cost = 1 ∧ e < i then t e else omitRoot i dummy out p
      some (passed, .inr (some v))

def NeedsRoot (other : Root U P → Bits n) (r : Request U) (a : Frame U P) : Prop :=
  ∀ p, a.reply = .inr (some p) → p.op - 1 ≠ i →
    (r.cost ≠ 1 ∨ i < p.op - 1) → out p = other p

theorem move_eq {other : Root U P → Bits n} (passed : Bool) {r : Request U} {a : Frame U P}
    (h : NeedsRoot i out other r a) :
    move i t dummy z out passed r a = move i t dummy z other passed r a := by
  unfold move
  split
  · rfl
  · rfl
  · rename_i p eq
    dsimp only
    by_cases hit : p.op - 1 = i
    · simp [omitRoot, hit]
    by_cases use : r.cost = 1 ∧ p.op - 1 < i
    · rw [ite_eq_left use, ite_eq_left use]
    · rw [ite_eq_right use, ite_eq_right use]
      unfold omitRoot
      rw [ite_eq_right hit, ite_eq_right hit, h p eq hit (by omega)]

def observe (passed : Bool) (tree : ReadTree (Bits n) T) : Option T :=
  if passed then some (tree.eval (ReadTree.cut i t))
  else (tree.continuation i t).map fun next ↦ next z

theorem reading_some (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T) {p : Root U P}
    (eq : a.reply = .inr (some p)) :
    reading r j a go =
      if r.cost = 1 then .ask p j (fun v ↦ go (.inr (some v)))
      else .reveal p (fun v ↦ go (.inr (some v))) := by
  rw [reading, eq]
  cases r <;> rfl

theorem observe_reading (passed : Bool) (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T) :
    observe i t z passed ((reading r j a go).fill (omitRoot i dummy out)) =
      (move i t dummy z out passed r a).bind fun b ↦
        observe i t z b.1 ((go b.2).fill (omitRoot i dummy out)) := by
  cases eq : a.reply with
  | inl => simp [reading, move, eq]
  | inr response =>
    cases response with
    | none => simp [reading, move, eq]
    | some p =>
      rw [reading_some r j a go eq, move, eq]
      by_cases cost : r.cost = 1 <;> by_cases hit : p.op - 1 = i <;> cases passed <;>
        simp [cost, hit, observe, Program.fill, ReadTree.continuation, ReadTree.probe,
          ReadTree.eval, ReadTree.cut]

end Proofs.BeeKEM.Security.Live.Public
