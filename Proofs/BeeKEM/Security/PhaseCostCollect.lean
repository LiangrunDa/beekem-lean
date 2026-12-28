module

public import Proofs.BeeKEM.Security.PhaseCollect
public import Proofs.BeeKEM.Security.RawMachine
public import Proofs.BeeKEM.Security.FlexMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open Cost (Tick)

variable {P : Suite} {W : Type} {n h N Q d L p a : Nat}

section Transfer

def moveRaw {D E : Raw.Cells P W n h N Q} (same : D = E) (V : Raw.Machine.Code D) :
    Raw.Machine.Code E :=
  fun j b ↦ { run := (V j b).run
              correct := by rw [← same]; exact (V j b).correct }

def moveFlex {D E : Flex.Cells P W n h N Q} (same : D = E) (V : Flex.Machine.Code D) :
    Flex.Machine.Code E :=
  fun j b ↦ { run := (V j b).run
              correct := by rw [← same]; exact (V j b).correct }

theorem moveRaw_steps {D E : Raw.Cells P W n h N Q} (same : D = E)
    {V : Raw.Machine.Code D} (cost : Raw.Machine.Limited V p) :
    Raw.Machine.Limited (moveRaw same V) p := cost

theorem moveFlex_steps {D E : Flex.Cells P W n h N Q} (same : D = E)
    {V : Flex.Machine.Code D} (cost : Flex.Machine.Limited V p) :
    Flex.Machine.Limited (moveFlex same V) p := cost

end Transfer

def address (i : Fin (d*L*Q)) : Fin d × Fin (L*Q) :=
  finProdFinEquiv.symm (i.cast (Nat.mul_assoc d L Q))

def rawCollect {D : Fin d → Raw.Cells P W n h N (L*Q)}
    (V : ∀ s, Tick (Raw.Machine.Code (D s))) :
    Raw.Machine.Code (collect D) :=
  fun i b ↦
    let t := address i
    let code := V t.1
    let next := code.value t.2 b
    { run := fun pool side vs out ↦
        let y := next.run pool side vs out
        ⟨y.value,code.steps+y.steps+8⟩
      correct := next.correct }

def flexCollect {D : Fin d → Flex.Cells P W n h N (L*Q)}
    (V : ∀ s, Tick (Flex.Machine.Code (D s))) :
    Flex.Machine.Code (collect D) :=
  fun i b ↦
    let t := address i
    let code := V t.1
    let next := code.value t.2 b
    { run := fun pool side aux vs out ↦
        let y := next.run pool side aux vs out
        ⟨y.value,code.steps+y.steps+8⟩
      correct := next.correct }

theorem rawCollect_steps {D : Fin d → Raw.Cells P W n h N (L*Q)}
    (V : ∀ s, Tick (Raw.Machine.Code (D s))) (setup : ∀ s, (V s).steps ≤ a)
    (price : ∀ s, Raw.Machine.Limited (V s).value p) :
    Raw.Machine.Limited (rawCollect V) (a+p+8) := by
  intro i b pool side vs out
  let t := address i
  exact Nat.add_le_add_right (Nat.add_le_add (setup t.1) (price t.1 t.2 b pool side vs out)) 8

theorem flexCollect_steps {D : Fin d → Flex.Cells P W n h N (L*Q)}
    (V : ∀ s, Tick (Flex.Machine.Code (D s))) (setup : ∀ s, (V s).steps ≤ a)
    (price : ∀ s, Flex.Machine.Limited (V s).value p) :
    Flex.Machine.Limited (flexCollect V) (a+p+8) := by
  intro i b pool side aux vs out
  let t := address i
  exact Nat.add_le_add_right (Nat.add_le_add (setup t.1) (price t.1 t.2 b pool side aux vs out)) 8

end Proofs.BeeKEM.Security.Live.Phase.Meter
