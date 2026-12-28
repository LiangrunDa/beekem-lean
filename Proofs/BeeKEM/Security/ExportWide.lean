module

public import Proofs.BeeKEM.Security.ExportUnifiedEfficient
public import Proofs.BeeKEM.Security.LinearPoolWide
public import Proofs.BeeKEM.Security.WideExportTerminal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Wide.Meter (prepare prepare_steps prepare_row prepare_root prepareBound prepare_poly
  play play_steps play_full play_single playBound play_poly fullMode singleMode)
open IdealSecret

variable {P : Suite} {n m q h : Nat} (enc : P.DK → Bits n)
    (i : Slot q) (x : Draw P m q h) (aux : P.PK)

def register : Tick (Slot q → P.PK) :=
  Cost.Path.table fun j ↦ ⟨if j = i then aux else (x.2 j).1.1, 3⟩

def derive (current : Option (Bits n)) : Tick (Slot q → Bits n) :=
  Cost.Path.table fun j ↦
    let z := match current with
      | some candidate => if j = i then candidate else output enc x j
      | none => output enc x j
    ⟨z, 6⟩

theorem register_value : (register i x aux).value = Function.update (tags x) i aux := by
  rw [register, table_value]
  funext j
  by_cases eq : j = i <;> simp [eq, tags]

theorem derive_row (z : Bits n) :
    (derive enc i x (some z)).value = Function.update (output enc x) i z := by
  rw [derive, table_value]
  funext j
  by_cases eq : j = i <;> simp [eq]

theorem derive_root : (derive enc i x none).value = output enc x :=
  table_value _

theorem register_steps : (register i x aux).steps ≤ (q+1)*6+2 :=
  table_steps (p := 3) fun _ ↦ le_rfl

theorem derive_steps (current : Option (Bits n)) :
    (derive enc i x current).steps ≤ (q+1)*9+2 :=
  table_steps (p := 6) fun _ ↦ le_rfl

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat)
    (A : Tagged P n m q) (decode : Bits n → P.SK) (pool : Index m q h → P.PK)
    (w : Side P n m q h) (vs : Fin h → Version P) (z : Bits n)

def row (b : Bool) : Tick Bool :=
  let ids := register i w.1.1 aux
  let vals := derive enc i w.1.1 (some (enc (P.share aux (decode z))))
  let setup := prepare fill i pool w.1.1 vs false
  let f := fullMode (if b then 0 else q+1) (Position.extend w.1.2 (e fill)) vals.value
  let result := play setup.value hh k f true (A ids.value)
  ⟨result.value, ids.steps + vals.steps + setup.steps + result.steps + 16⟩

def terminal : Tick Bool :=
  let ids := register i w.1.1 aux
  let vals := derive enc i w.1.1 none
  let setup := prepare fill i pool w.1.1 vs true
  let f := singleMode w.1.2 (e fill) z vals.value i
  let result := play setup.value hh k f false (A ids.value)
  ⟨result.value, ids.steps + vals.steps + setup.steps + result.steps + 16⟩

theorem row_value (b : Bool) :
    (row enc i aux hh e fill k A decode pool w vs z b).value =
      total k (A (Function.update (tags w.1.1) i aux))
        (render hh fill i pool w.1.1 vs) w.1.2 (e fill)
        (Function.update (output enc w.1.1) i (enc (P.share aux (decode z)))) b := by
  simp only [row, register_value, derive_row, play_full, prepare_row]

theorem terminal_value :
    (terminal enc i aux hh e fill k A pool w vs z).value =
      score k (A (Function.update (tags w.1.1) i aux))
        (terminalMachine hh fill i pool w.1.1 vs) i w.1.2 (e fill) z (output enc w.1.1) := by
  simp only [terminal, register_value, derive_root, play_single, prepare_root]

def rowCode (enc : P.DK → Bits n) (decode : Bits n → P.SK) :
    Linear.Machine.Code (rowTest hh e fill k A enc decode) :=
  fun j b ps ↦ {
    run := fun s a _ v c ↦ row enc j a hh e fill k A decode ps s v c b
    correct := fun s a _ v c ↦ row_value enc j a hh e fill k A decode ps s v c b }

def rootCode (enc : P.DK → Bits n) :
    Linear.Machine.FinalCode (rootTest hh e fill k A enc) :=
  fun j ps ↦ {
    run := fun s a _ v c ↦ terminal enc j a hh e fill k A ps s v c
    correct := fun s a _ v c ↦ terminal_value enc j a hh e fill k A ps s v c }

def bound (q h N : Nat) :=
  ((q+1)*6+2) + ((q+1)*9+2) + prepareBound q h N + playBound q h N + 16

theorem row_limit (enc : P.DK → Bits n) (decode : Bits n → P.SK)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    Linear.Machine.Limited (rowCode hh e fill k A enc decode) (bound q h (count m q h)) := by
  intro j b ps s a _ v c
  let val := some (enc (P.share a (decode c)))
  let f : Wide.Meter.Handler P n m := fullMode (if b then 0 else q+1)
    (Position.extend s.1.2 (e fill)) (derive enc j s.1.1 val).value
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (register_steps j s.1.1 a)
      (derive_steps enc j s.1.1 val)) (prepare_steps fill j ps s.1.1 v false))
    (play_steps _ hh k f true (queries (register j s.1.1 a).value))) 16

theorem root_limit (enc : P.DK → Bits n) (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    Linear.Machine.FinalLimited (rootCode hh e fill k A enc) (bound q h (count m q h)) := by
  intro j ps s a _ v c
  let f : Wide.Meter.Handler P n m := singleMode s.1.2 (e fill) c (derive enc j s.1.1 none).value j
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (register_steps j s.1.1 a)
      (derive_steps enc j s.1.1 none)) (prepare_steps fill j ps s.1.1 v true))
    (play_steps _ hh k f false (queries (register j s.1.1 a).value))) 16

theorem bound_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z)) := by
  have Q := pq.add (PolyBound.const 1)
  have ids := (Q.mul (PolyBound.const 6)).add (PolyBound.const 2)
  have vals := (Q.mul (PolyBound.const 9)).add (PolyBound.const 2)
  exact (((ids.add vals).add (prepare_poly pq ph pn)).add (play_poly pq ph pn)).add
    (PolyBound.const 16)

end Proofs.BeeKEM.Security.Live.Wide.Derived.Meter
