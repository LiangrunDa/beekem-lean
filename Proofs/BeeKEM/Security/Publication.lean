module

public import Proofs.BeeKEM.Security.Endpoint
public import Proofs.BeeKEM.Security.Observable
public import Proofs.BeeKEM.Security.Reliability

@[expose] public section

namespace Proofs.BeeKEM.Security

open IdealSecret SingleChallenge

variable {U Ω S R : Type} {P : Suite} {n : Nat}

def Published (i : Nat) (q : Query U) : Message U P → Prop
  | .add x _ => ∃ u, q = .add u x i
  | .remove x _ => ∃ u, q = .remove u x i
  | .update u .. => q = .update u i

variable [DecidableEq U]

def Keeps (x y : Sample U P) (q : Query U) :=
  ∀ i ∈ y.seen, (i ∈ x.seen ∧ x.net.msg i = y.net.msg i) ∨ Published i q (y.net.msg i)

theorem Keeps.refl (x : Sample U P) (q : Query U) : Keeps x x q :=
  fun _ hi ↦ .inl ⟨hi, rfl⟩

namespace Controller

variable {D : Controller U Ω S R P n}

structure Publishes (D : Controller U Ω S R P n) : Prop where
  empty : ∀ k ω, (D.sample (D.init k ω).1).seen = ∅
  new : ∀ k ω s r, (∀ u j, r ≠ .challenge u j) → (∀ u j, r ≠ .reveal u j) →
    let a := D.step k ω s r
    Keeps (D.sample s) (D.sample a.state) (r.record a)

theorem Publishes.call (h : D.Publishes) (k : Nat) (ω : Coins Ω (Bits n))
    (st : State U S × Nat) (r : Request U) (v : Option Bool) :
    let a := D.source.game.call k ω st r v
    Keeps (D.sample st.1.1) (D.sample a.state.1.1) (r.record a) := by
  cases r with
  | challenge u j =>
    rcases v with _ | (_ | _) <;> exact Keeps.refl _ _
  | reveal u j => rcases v with _ | (_ | _) <;> exact Keeps.refl _ _
  | _ =>
    rcases v with _ | (_ | _) <;>
      exact h.new k ω.1 st.1.1 _ (by simp) (by simp)

theorem Publishes.trace (h : D.Publishes) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : State U S × Nat) (a : Strategy U (Reply n R)) :
    let x := D.sample st.1.1
    let y := D.sample (D.source.game.finish k ω w j st a).1.1
    let qs := (D.source.game.execute k ω w j st a).log
    ∀ i ∈ y.seen, (i ∈ x.seen ∧ x.net.msg i = y.net.msg i) ∨
      ∃ q ∈ qs, Published i q (y.net.msg i) := by
  induction a generalizing j st with
  | stop => exact fun _ hi ↦ .inl ⟨hi, rfl⟩
  | ask r next ih =>
    let v := if r.cost = 0 then none else some (w j)
    let a := D.source.game.call k ω st r v
    dsimp only
    intro i hi
    rcases ih a.reply (j + r.cost) a.state i hi with ⟨mid, step⟩ | ⟨q, mem, made⟩
    · rcases h.call k ω st r v i mid with ⟨old, same⟩ | made
      · exact .inl ⟨old, same.trans step⟩
      · exact .inr ⟨r.record a, List.mem_cons_self, step ▸ made⟩
    · exact .inr ⟨q, List.mem_cons_of_mem _ mem, made⟩

def final (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R)) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) : Sample U P :=
  D.sample (D.source.game.finalState A k w ω).1.1

theorem final_graph (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R)) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    (D.final A k w ω).net.dag = (D.source.game.run A k w ω).dag :=
  D.source.game.finalState_graph A k w ω

theorem Publishes.recorded (h : D.Publishes) (A : Game.Player U (Reply n R)) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    let y := D.final A k w ω
    let qs := (D.source.game.run A k w ω).log
    RecordsAdds y.net y.seen qs ∧
      ∀ i ∈ y.seen, y.net.isUpdate i = true → IsUpdate qs i := by
  let y := D.final A k w ω
  let qs := (D.source.game.run A k w ω).log
  have issued (i : Nat) (hi : i ∈ y.seen) : ∃ q ∈ qs, Published i q (y.net.msg i) := by
    let start := D.source.game.init k ω
    rcases h.trace k ω w 0 start.1 (A start.2) i hi with ⟨old, _⟩ | done
    · change i ∈ (D.sample (D.init k ω.1).1).seen at old
      simp [h.empty] at old
    · exact done
  constructor
  · intro i hi x p eq
    obtain ⟨q, mem, made⟩ := issued i hi
    change y.net.msg i = .add x p at eq
    rw [eq, Published] at made
    obtain ⟨u, rfl⟩ := made
    exact ⟨u, mem⟩
  · intro i hi update
    obtain ⟨q, mem, made⟩ := issued i hi
    change y.net.isUpdate i = true at update
    cases eq : y.net.msg i with
    | update u patch ds =>
      rw [eq, Published] at made
      exact ⟨u, made ▸ mem⟩
    | _ => simp [Network.isUpdate, eq] at update

end Controller
end Proofs.BeeKEM.Security
