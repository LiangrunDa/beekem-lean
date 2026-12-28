module

public import Proofs.BeeKEM.Security.SelectCostActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open Cost (Tick ViewBound)
open Cost.Exposed (AnswerTo)
open IdealSecret

variable {U σ : Type} {P : Suite} {n q p u : Nat}
    (C : Actor U (AnswerTo U P n) σ) (V : Service U P n)
    (k : Nat) (t : Nat → Bits n) (w : Nat → Bool)

def walk : Nat → σ → Public.State U P → Nat → Tick (Transcript U)
  | 0, a, s, _ =>
    let decide := C.move a
    ⟨⟨Public.graph s, [], final decide.value, false⟩, decide.steps + 5⟩
  | d+1, a, s, j =>
    let choice := C.move a
    match choice.value with
    | .inl b => ⟨⟨Public.graph s, [], b, false⟩, choice.steps + 5⟩
    | .inr r =>
      let call := V.step k s r
      let reply := V.reply t w j r call.value
      let next := C.resume a reply.value
      let run := walk d next.value call.value.state (j+r.cost)
      ⟨run.value.record r call.value,
        choice.steps + call.steps + reply.steps + next.steps + run.steps + 12⟩

def turn (p u : Nat) := p + u + (u+8) + p + 12

def walkBound (d p u : Nat) := d * turn p u + (p+5)

theorem walk_steps (actor : C.Within q p) (serv : V.Within q u) (d e : Nat)
    (a : σ) (s : Public.State U P) (j : Nat) (past : C.Reached e a)
    (seen : V.Reached k e s) (room : e + d ≤ q) :
    (C.walk V k t w d a s j).steps ≤ walkBound d p u := by
  induction d generalizing e a s j with
  | zero =>
    rw [walkBound, Nat.zero_mul, Nat.zero_add]
    exact Nat.add_le_add_right (actor.move _ _ past room) 5
  | succ d ih =>
    have left : e < q := by omega
    have move := actor.move e a past left.le
    simp only [walk]
    split
    · dsimp only
      unfold walkBound
      omega
    · rename_i r asked
      let y := V.reply t w j r (V.step k s r).value
      have call := serv.step k e s seen left r
      have answer := V.reply_steps serv t w j k e s seen left r
      have next := actor.resume e a r past left asked y.value
      have run := ih (e+1) _ _ (j+r.cost) (.after past asked y.value) (.after seen r) (by omega)
      dsimp only [y] at next run ⊢
      unfold walkBound at run ⊢
      rw [Nat.succ_mul]
      unfold turn at run ⊢
      omega

theorem walk_congr (d : Nat) (a : σ) (s : Public.State U P) (j : Nat)
    {v : Nat → Bits n} {b : Nat → Bool}
    (same : ∀ l, j ≤ l → l < j+d → t l = v l ∧ w l = b l) :
    C.walk V k t w d a s j = C.walk V k v b d a s j := by
  induction d generalizing a s j with
  | zero => rfl
  | succ d ih =>
    simp only [walk]
    split
    · rfl
    · rename_i r _
      have pair := same j le_rfl (by omega)
      have eq : V.reply t w j r (V.step k s r).value =
          V.reply v b j r (V.step k s r).value := by
        simp only [Service.reply, pair.1, pair.2]
      rw [eq]
      have cost : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
      rw [ih _ _ (j+r.cost) (fun l lo hi ↦ same l (by omega) (by omega))]

variable [DecidableEq U] {I : Public.Inputs U P} {out : Public.Root U P → Bits n}

theorem walk_value (ok : V.Implements I out) (d : Nat) (a : σ) (s : Public.State U P) (j : Nat)
    {T : Type} (save : Transcript U → T) :
    save (C.walk V k t w d a s j).value =
      ((I.script k s j save (C.compile d a)).fill out).eval (Controller.schedule w t) := by
  induction d generalizing a s j save with
  | zero => rfl
  | succ d ih =>
    simp only [walk, compile]
    cases (C.move a).value with
    | inl => rfl
    | inr r =>
      simp only [Public.Inputs.script, Public.reading_eval, ok.step, ok.reply]
      exact ih _ _ _ (fun x ↦ save (x.record r (I.plain k s r)))

theorem walk_log (ok : V.Implements I out) (d e : Nat) (a : σ)
    (s : Public.State U P) (j : Nat) (seen : V.Reached k e s) (room : e + d ≤ q) :
    let tr := (C.walk V k t w d a s j).value
    tr.log.length ≤ d ∧ ViewBound tr.log q := by
  induction d generalizing e a s j with
  | zero => simp [walk, ViewBound]
  | succ d ih =>
    simp only [walk]
    split
    · simp [ViewBound]
    · rename_i r _
      let y := V.reply t w j r (V.step k s r).value
      obtain ⟨len, views⟩ := ih (e+1) (C.resume a y.value).value _ (j+r.cost)
        (.after seen r) (by omega)
      refine ⟨Nat.succ_le_succ len, ?_⟩
      intro u z mem
      rcases List.mem_cons.mp mem with eq | old
      · rw [ok.step] at eq
        cases r <;> simp [Request.record] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact (Cost.Exposed.plain_view I k s _).trans ((ok.size seen).trans (by omega))
      · exact views _ _ old

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
