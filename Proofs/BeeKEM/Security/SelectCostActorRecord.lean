module

public import Proofs.BeeKEM.Security.SelectCostActorRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open Cost (Tick ViewBound)
open Cost.Exposed (AnswerTo zero)
open IdealSecret Position

variable {U σ Ω : Type} {P : Suite} {n p u : Nat}
    (C : Actor U (AnswerTo U P n) σ) (V : Service U P n) (k q : Nat)

def run (t : Prefix (Bits n) q) (w : Prefix Bool q) : Tick (Transcript U) :=
  let init := C.boot (.inl (.ready V.ready.value))
  let result := C.walk V k (extend t zero) (extend w false) q init.value (none, ∅) 0
  ⟨result.value, V.ready.steps + init.steps + result.steps + 4*q + 9⟩

def runBound (q p u : Nat) := u + p + walkBound q p u + 4*q + 9

theorem run_steps (actor : C.Within q p) (serv : V.Within q u)
    (t : Prefix (Bits n) q) (w : Prefix Bool q) : (C.run V k q t w).steps ≤ runBound q p u := by
  apply Nat.add_le_add_right _ 9
  apply Nat.add_le_add_right _ (4*q)
  apply Nat.add_le_add (Nat.add_le_add serv.ready (actor.boot _))
  exact C.walk_steps V k _ _ actor serv q 0 _ _ 0 (.start _) .start (Nat.zero_add _).le

theorem run_poly {q p u : Nat → Nat} (pq : PolyBound q) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ runBound (q z) (p z) (u z)) :=
  let step := (((pp.add pu).add (pu.add (PolyBound.const 8))).add pp).add (PolyBound.const 12)
  let run := (pq.mul step).add (pp.add (PolyBound.const 5))
  (((pu.add pp).add run).add ((PolyBound.const 4).mul pq)).add (PolyBound.const 9)

variable [DecidableEq U] {I : Public.Inputs U P} {out : Public.Root U P → Bits n}

theorem run_log (ok : V.Implements I out)
    (t : Prefix (Bits n) q) (w : Prefix Bool q) :
    let tr := (C.run V k q t w).value
    tr.log.length ≤ q ∧ ViewBound tr.log q :=
  C.walk_log V k (extend t zero) (extend w false) ok q 0 _ _ 0 .start (Nat.zero_add _).le

theorem run_value (ok : V.Implements I out) (t : Nat → Bits n) (w : Nat → Bool) :
    (C.run V k q (restrict q t) (restrict q w)).value =
      ((I.tree (C.player q) k).fill out).eval (Controller.schedule w t) := by
  simp only [run, ok.ready]
  have same : ∀ j, 0 ≤ j → j < 0+q →
      extend (restrict q t) zero j = t j ∧ extend (restrict q w) false j = w j :=
    fun j _ h ↦ ⟨read_prefix _ _ _ j (by omega), read_prefix _ _ _ j (by omega)⟩
  rw [C.walk_congr V k _ _ q _ _ 0 same]
  exact C.walk_value V k t w ok q _ _ 0 id

variable (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (ok : V.Implements (D.publicInputs x) (fun p ↦ f x p.op (D.rootOutput x p)))

include ok

theorem visible (t : Nat → Bits n) (w : Nat → Bool) :
    (C.run V k q (restrict q t) (restrict q w)).value =
      Public.visible ((D.derived f).game.run (C.player q) k w (x,t)) := by
  rw [C.run_value V k q ok, D.derived_tree]

theorem guess (t : Nat → Bits n) (w : Nat → Bool) :
    (C.run V k q (restrict q t) (restrict q w)).value.guess =
      ((D.derived f).game.run (C.player q) k w (x,t)).guess := by
  rw [C.visible V k q D f x ok]
  rfl

theorem stable {t v : Nat → Bits n} {w b : Nat → Bool}
    (same : ∀ j < q, t j = v j ∧ w j = b j) :
    Public.visible ((D.derived f).game.run (C.player q) k w (x,t)) =
      Public.visible ((D.derived f).game.run (C.player q) k b (x,v)) := by
  have left : restrict q t = restrict q v := funext fun j ↦ (same j.val
    (Finset.mem_range.mp j.property)).1
  have right : restrict q w = restrict q b := funext fun j ↦ (same j.val
    (Finset.mem_range.mp j.property)).2
  rw [← C.visible V k q D f x ok, ← C.visible V k q D f x ok, left, right]

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
