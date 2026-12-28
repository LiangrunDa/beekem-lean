module

public import Proofs.BeeKEM.Security.OracleOneKeySelect
public import Proofs.BeeKEM.Security.OracleSingleCostFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.OneKey.Meter

open Cost (Tick)
open Cost.Path (table table_steps table_value)

structure Input (P : Suite) where
  focus : P.PK
  recipient : P.PK
  tested : P.DK

variable {P : Suite} {W : Type} {N p : Nat}

def challenge (b : Bool) (x : (Batch.Pair P × Batch.Pair P) × P.DK) : Input P :=
  ⟨x.1.1.1, x.1.2.1, if b then P.share x.1.2.1 x.1.1.2 else x.2⟩

variable (i : Nat) (t : Batch.Tape P W N) (y : Input P)

def peer (j : Fin N) : P.PK :=
  if j.val = i then y.recipient else (t.2.1.2 j).1

def key (j : Fin N) : P.DK :=
  if j.val = i then y.tested else
    if i ≤ j.val then P.share y.focus (t.2.1.2 j).2 else t.2.2.1 j

def setup (N : Nat) := 3*(1 + (N+1) + N + N) + 28

variable (empty : Bool) (finish : Batch.Public P N → (Fin N → P.DK) → Tick Bool)

def assemble : Tick Bool :=
  if i < N then
    let peers := table fun j ↦ (⟨peer i t y j, 5⟩ : Tick P.PK)
    let keys := table fun j ↦ (⟨key i t y j, 8⟩ : Tick P.DK)
    let out := finish ⟨y.focus, peers.value⟩ keys.value
    ⟨out.value, out.steps + peers.steps + keys.steps + setup N⟩
  else ⟨empty, setup N⟩

theorem assemble_value :
    (assemble i t y empty finish).value =
      if i < N then (finish ⟨y.focus, peer i t y⟩ (key i t y)).value else empty := by
  unfold assemble
  split
  · simp only [table_value]
  · rfl

def overhead (N : Nat) := N*8+2 + (N*11+2) + setup N

theorem assemble_steps (bound : ∀ a b, (finish a b).steps ≤ p) :
    (assemble i t y empty finish).steps ≤ p + overhead N := by
  unfold assemble overhead
  split
  · rw [← Nat.add_assoc, ← Nat.add_assoc]
    apply Nat.add_le_add_right _ (setup N)
    apply Nat.add_le_add
    · apply Nat.add_le_add (bound _ _)
      exact table_steps (p := 5) fun _ ↦ le_rfl
    · exact table_steps (p := 8) fun _ ↦ le_rfl
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

theorem overhead_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ overhead (N z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let count := ((one.add (pn.add one)).add pn).add pn
  let init := ((PolyBound.const 3).mul count).add (PolyBound.const 28)
  let peers := (pn.mul (PolyBound.const 8)).add two
  let keys := (pn.mul (PolyBound.const 11)).add two
  (peers.add keys).add init

theorem trial_eq (C : Batch.HKR P W) (b : Bool) (x : Sample P W C.count) :
    (compile C C.count).play i b x =
      if i < C.count then
        let z := challenge (P := P) b x.2
        C.finish x.1.1 ⟨z.focus, peer i x.1 z⟩ x.1.2.2.2 (key i x.1 z)
      else false := by
  by_cases hi : i < C.count
  · simp only [Program.play, compile, hi, ↓reduceIte, ↓reduceDIte, replace,
      challenge, Fin.ext_iff]
    rfl
  · simp [Program.play, compile, hi]

end Proofs.BeeKEM.Security.Oracle.OneKey.Meter
