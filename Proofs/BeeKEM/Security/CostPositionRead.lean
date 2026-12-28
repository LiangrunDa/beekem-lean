module

public import Proofs.BeeKEM.Security.CostPositionDepth
public import Proofs.BeeKEM.Security.OperationOnce

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Selected

open IdealSecret Controller

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n q : Nat} {rank : S → Nat}
  {D : Controller U Ω S R P n}

theorem seen_card (num : D.Numbered rank) {s : S} (lim : rank s ≤ q + 1) :
    (D.sample s).seen.card ≤ q := by
  have sub : (D.sample s).seen ⊆ Finset.Icc 1 q := by
    intro i hi
    have h := num.present s i hi
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  simpa using Finset.card_le_card sub

def Shows (D : Controller U Ω S R P n) (k : Nat) : Prop :=
  ∀ x s u, (D.step k x s (.compromise u)).seen ⊆ (D.sample s).seen

variable (D)

def secret (w : Sample U P) (u : U) : Option Nat → Tick (Option (Bits n))
  | none => ⟨none, 1⟩
  | some e =>
    if e ∈ w.seen then
      match w.ops e with
      | .update y τ =>
        if y = u then
          let h := height w (w.net.dag.past e)
          ⟨some (D.encode (w.keys.sk (τ.key h.value))), h.steps + 10⟩
        else ⟨none, 5⟩
      | _ => ⟨none, 4⟩
    else ⟨none, 2⟩

theorem secret_value (s : S) (u : U) (c : Nat) :
    (secret D (D.sample s) u (D.index s u c)).value = D.lookup s u c := by
  unfold Controller.lookup
  cases hi : D.index s u c with
  | none => rfl
  | some e =>
    by_cases mem : e ∈ (D.sample s).seen
    · have depth := height_value ((D.sample s).closed e mem)
      cases eq : (D.sample s).ops e with
      | update y τ =>
        by_cases h : y = u <;>
          simp [secret, mem, eq, Action.output, Action.author, h, depth]
      | _ => simp [secret, mem, eq, Action.output]
    · simp [secret, mem]

theorem secret_steps {w : Sample U P} (size : w.seen.card ≤ q) (u : U) (idx : Option Nat) :
    (secret D w u idx).steps ≤ heightBound q + 10 := by
  cases idx with
  | none => exact (show 1 ≤ heightBound q + 10 from by omega)
  | some e =>
    rw [secret]
    split
    · rename_i mem
      have len := (Finset.card_le_card (w.closed e mem)).trans size
      cases h : w.ops e with
      | update y τ =>
        dsimp only
        split
        · exact Nat.add_le_add_right (height_steps w len) 10
        · exact (show 5 ≤ heightBound q + 10 from by omega)
      | _ => exact (show 4 ≤ heightBound q + 10 from by omega)
    · exact (show 2 ≤ heightBound q + 10 from by omega)

def fetch (s : State U S) (u : U) (c : Nat) : Tick (Answer (State U S) (Option (Bits n))) :=
  let w := D.sample s.1
  let idx := D.index s.1 u c
  let reply := if (u, c) ∈ s.2 then (⟨none, 1⟩ : Tick (Option (Bits n)))
    else secret D w u idx
  let used := if reply.value.isSome then insert (u, c) s.2 else s.2
  ⟨⟨(s.1, used), reply.value, idx.getD 0, w.seen, false⟩, reply.steps + 9⟩

theorem fetch_value (s : State U S) (u : U) (c : Nat) :
    (fetch D s u c).value = D.fetch s u c := by
  by_cases mem : (u, c) ∈ s.2 <;>
    simp [fetch, mem, secret_value, Controller.fetch, Controller.read]

theorem fetch_steps {s : State U S} (size : (D.sample s.1).seen.card ≤ q) (u : U) (c : Nat) :
    (fetch D s u c).steps ≤ heightBound q + 19 := by
  by_cases mem : (u, c) ∈ s.2
  · simp only [fetch, mem, ite_true]
    omega
  · simp only [fetch, mem, ite_false]
    exact Nat.add_le_add_right (secret_steps D size _ _) 9

def respond (k : Nat) (x : Ω) (s : State U S) :
    Request U → Tick (Answer (State U S) (Reply n R))
  | .reveal u c | .challenge u c =>
    let z := fetch D s u c
    let a := z.value
    ⟨⟨a.state, .inr a.reply, a.op, a.seen, a.autoWin⟩, z.steps + 2⟩
  | r =>
    let a := D.step k x s.1 r
    ⟨⟨(a.state, s.2), .inl a.reply, a.op, a.seen, a.autoWin⟩, 4⟩

@[simp] theorem respond_value (k : Nat) (x : Ω) (s : State U S) (r : Request U) :
    (respond D k x s r).value = D.plain k x s r := by
  cases r <;> first | rfl | simp only [respond, fetch_value]; rfl

theorem respond_steps {s : State U S} (size : (D.sample s.1).seen.card ≤ q)
    (k : Nat) (x : Ω) (r : Request U) :
    (respond D k x s r).steps ≤ heightBound q + 21 := by
  cases r with
  | challenge | reveal => exact Nat.add_le_add_right (fetch_steps D size _ _) 2
  | _ => exact (show 4 ≤ heightBound q + 21 from by omega)

end Proofs.BeeKEM.Security.Cost.Selected
