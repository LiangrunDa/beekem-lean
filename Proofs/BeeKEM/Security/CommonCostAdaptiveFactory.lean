module

public import Proofs.BeeKEM.Security.CommonCostAdaptivePrint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

open Cost (Tick)

structure Factory (P : Suite) (m q h L : Nat) (I σ : Type) where
  start : I → Tick σ
  query : σ → Tick (Option (Field m q))
  next : σ → ∀ a : Field m q, a.Answer P h → Tick σ
  output : σ → Builder m q L

namespace Factory

variable {P : Suite} {m q h L u : Nat} {I σ : Type} (F : Factory P m q h L I σ)

structure Within (u : Nat) : Prop where
  start : ∀ input, (F.start input).steps ≤ u
  query : ∀ s, (F.query s).steps ≤ u
  next : ∀ s a b, (F.next s a b).steps ≤ u
  output : ∀ s, (F.output s).Within u

def step (s : σ) : Tick (Sheet m q L ⊕ Field m q) :=
  let cmd := F.query s
  match cmd.value with
  | none =>
    let out := (F.output s).emit
    ⟨.inl out.value,cmd.steps + out.steps + 3⟩
  | some a => ⟨.inr a,cmd.steps + 3⟩

def compile : Controller P m q h I (Sheet m q L) σ where
  start := F.start
  step := F.step
  next := F.next
  stop s := (F.output s).emit

def cost (m q L u : Nat) := u + Builder.price m q L u + 3

theorem within (ok : F.Within u) : F.compile.Within (cost m q L u) := by
  have small : u ≤ cost m q L u := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  refine ⟨fun input ↦ (ok.start input).trans small, ?_,
    fun s a b ↦ (ok.next s a b).trans small, fun s ↦ ?_⟩
  · intro s
    change (F.step s).steps ≤ _
    simp only [step]
    split
    · exact Nat.add_le_add_right (Nat.add_le_add (ok.query s)
        ((F.output s).emit_steps (ok.output s))) 3
    · exact Nat.add_le_add_right ((ok.query s).trans (Nat.le_add_right _ _)) 3
  · exact ((F.output s).emit_steps (ok.output s)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem cost_poly {m q L u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (m z) (q z) (L z) (u z)) :=
  (pu.add (Builder.price_poly pm pq pl pu)).add (PolyBound.const 3)

def finish (w : Inputs P m q h) : Nat → σ → σ × List (Field m q)
  | 0, s => (s,[])
  | d+1, s =>
    match (F.query s).value with
    | none => (s,[])
    | some a =>
      let result := finish w d (F.next s a (w a)).value
      (result.1,a::result.2)

theorem expand_value (w : Inputs P m q h) (d : Nat) (s : σ) :
    (F.compile.expand d s).eval w =
      ((F.output (F.finish w d s).1).emit.value,(F.finish w d s).2) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Controller.expand, finish]
    simp only [compile,step] at ih ⊢
    cases (F.query s).value with
    | none => rfl
    | some => simp only [Decision.eval,ih]

variable (d : Nat) (input : I) (w : Inputs P m q h)

def result := F.finish w d (F.start input).value

theorem tree_value :
    (F.compile.tree d input).eval w =
      ((F.output (F.result d input w).1).emit.value,(F.result d input w).2) :=
  F.expand_value w d _

theorem design_value (k : Nat) :
    ((F.compile.tree d input).eval w).1.design k =
      let last := F.output (F.result d input w).1
      last.menu.design k last.access := by
  rw [tree_value]
  exact Builder.emit_design _ k

end Factory

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet
