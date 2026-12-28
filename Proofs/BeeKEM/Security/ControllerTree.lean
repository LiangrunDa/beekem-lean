module

public import Proofs.BeeKEM.Security.Numbered
public import Proofs.BeeKEM.Security.ReadTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Controller

open IdealSecret SingleChallenge

variable {U Ω S R T : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (D : Controller U Ω S R P n)

def plain (k : Nat) (x : Ω) (s : State U S) (r : Request U) : Answer (State U S) (Reply n R) :=
  (D.source.prepare k x s (fun _ ↦ false) r).real

def reading (s : State U S) (r : Request U) (j : Nat) (a : Answer (State U S) (Reply n R))
    (go : Reply n R → ReadTree (Bits n) T) : ReadTree (Bits n) T :=
  match r with
  | .challenge u c =>
    match D.read s u c with
    | none => go (.inr none)
    | some x => .ask (a.op - 1) j x (fun z ↦ go (.inr (some z)))
  | .reveal u c =>
    match D.read s u c with
    | none => go (.inr none)
    | some x => .reveal (a.op - 1) x (fun z ↦ go (.inr (some z)))
  | _ => go a.reply

def script (k : Nat) (x : Ω) (s : State U S) (j : Nat) (save : Transcript U → T) :
    Strategy U (Reply n R) → ReadTree (Bits n) T
  | .stop b => .stop (save ⟨D.source.graph s, [], b, false⟩)
  | .ask r next =>
    let a := D.plain k x s r
    D.reading s r j a (fun z ↦
      script k x a.state (j + r.cost) (fun t ↦ save (t.record r a)) (next z))

def tree (A : Game.Player U (Reply n R)) (k : Nat) (x : Ω) :
    ReadTree (Bits n) (Transcript U) :=
  let p := D.source.init k x
  D.script k x p.1 0 id (A p.2)

def schedule (w : Nat → Bool) (t : Nat → Bits n) : ReadTree.Policy (Bits n) :=
  fun _ j v ↦ if w j then v else t j

variable (k : Nat) (x : Ω) (s : State U S) (j : Nat)

theorem plain_record (t : Nat → Bits n) (w : Nat → Bool) (r : Request U) :
    let a := D.plain k x s r
    let b := D.transition k (x, t) s j r (w j)
    b.state = (a.state, j + r.cost) ∧ r.record b = r.record a ∧ b.autoWin = a.autoWin := by
  cases r <;> cases w j <;> exact ⟨rfl, rfl, rfl⟩

theorem reading_eval (t : Nat → Bits n) (w : Nat → Bool) (r : Request U)
    (go : Reply n R → ReadTree (Bits n) T) :
    let p := schedule w t
    let a := D.plain k x s r
    (D.reading s r j a go).eval p =
      (go (D.transition k (x, t) s j r (w j)).reply).eval p := by
  cases r with
  | challenge u c =>
    dsimp only
    rw [(D.challenge k (x, t) s j u c (w j)).2]
    cases h : D.read s u c <;> simp [reading, h, ReadTree.eval, schedule]
  | reveal u c =>
    dsimp only
    rw [(D.reveal k (x, t) s j u c (w j)).2]
    cases h : D.read s u c <;> simp [reading, h, ReadTree.eval]
  | _ => rfl

theorem script_eval (t : Nat → Bits n) (w : Nat → Bool) (save : Transcript U → T)
    (a : Strategy U (Reply n R)) :
    (D.script k x s j save a).eval (schedule w t) =
      save (D.source.game.execute k (x, t) w j (s, j) a) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    rw [script, D.reading_eval, Game.execute]
    dsimp only
    rw [ih]
    obtain ⟨state, entry, auto⟩ := D.plain_record k x s j t w r
    unfold transition at state entry auto
    simp only [Transcript.record, transition, state, entry, auto]

theorem tree_eval (A : Game.Player U (Reply n R)) (t : Nat → Bits n) (w : Nat → Bool) :
    (D.tree A k x).eval (schedule w t) = D.source.game.run A k w (x, t) :=
  D.script_eval _ _ _ _ _ _ id _

theorem script_fresh (save : Transcript U → T) (a : Strategy U (Reply n R)) :
    (D.script k x s j save a).Fresh (fun _ o ↦ o) (fun i ↦ j ≤ i) := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r next ih =>
    rw [script]
    let b := D.plain k x s r
    let go := fun z ↦ D.script k x b.state (j + r.cost) (fun t ↦ save (t.record r b)) (next z)
    have tail (z : Reply n R) : (go z).Fresh (fun _ o ↦ o) (fun i ↦ j + r.cost ≤ i) :=
      ih z _ _ _
    change (D.reading s r j b go).Fresh _ _
    clear_value b go
    cases r with
    | challenge u c =>
      simp only [Request.cost] at tail
      rw [reading]
      split
      · exact (tail _).mono (fun i h ↦ by omega)
      · exact ⟨le_rfl, fun z ↦ (tail _).mono (fun i h ↦ by dsimp at h ⊢; omega)⟩
    | reveal u c =>
      rw [reading]
      split
      · exact tail _
      · exact fun _ ↦ tail _
    | _ => exact tail _

theorem tree_fresh (A : Game.Player U (Reply n R)) :
    (D.tree A k x).Fresh (fun _ o ↦ o) (fun _ ↦ True) :=
  (D.script_fresh _ _ _ 0 id _).mono (fun _ _ ↦ trivial)

end Proofs.BeeKEM.Security.Controller
