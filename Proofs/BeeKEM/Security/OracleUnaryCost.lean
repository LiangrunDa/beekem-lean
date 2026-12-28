module

public import Proofs.BeeKEM.Security.OracleUnaryMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

namespace Machine

variable {A X : Type} (M : Machine A X) {n w : Nat}

open Live.Wide.Select.Meter.Log (fillBound fill_poly)

variable {p : Program A} {r : Nat}

theorem read_bound (cheap : p.Within M.price r) (t : Bits w) :
    (M.read p t).steps ≤ fillBound r 5 + r + 4 ∧
    M.price (M.read p t).value (r+M.fee) := by
  obtain ⟨le,h⟩ := cheap
  obtain ⟨u,s,ok⟩ := h (take p.width t)
  constructor
  · have steps := pull_steps p t
    have le' : fillBound p.width 5 ≤ fillBound r 5 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _
    change (pull p t).steps + 2 ≤ _
    omega
  · change M.price ((pull p t).value.getD M.idle) _
    rw [pull_value]
    cases eq : (p.read (take p.width t)).value with
    | none => exact M.mono M.idle_cost (Nat.le_add_left _ _)
    | some a => exact M.mono (ok a eq) (by omega)

def work (n r d : Nat) : Nat :=
  (n+1)*(r+1)+2*(fillBound r 5 + r + 4)+2*(r+d+d)+14

theorem prepare_cost (v : Fin n → Program A) (good : ∀ i, (v i).Within M.price r)
    (s : Fin n × (Bits (budget v) × X) × Bits (budget v)) :
    (M.prepare v s).steps ≤ work n r M.fee ∧
    M.price (M.prepare v s).value (r+M.fee+M.fee) := by
  obtain ⟨ld,lp⟩ := M.read_bound (good s.1) s.2.1.1
  obtain ⟨rd,rp⟩ := M.read_bound (good s.1) s.2.2
  constructor
  · have lt := M.sim_cost lp true s.2.1.2
    have lf := M.sim_cost lp false s.2.1.2
    have cap := Nat.mul_le_mul_left (n+1)
      (Nat.add_le_add_right (budget_le v (fun i ↦ (good i).1)) 1)
    dsimp only [prepare,combine,work]
    omega
  · dsimp only [prepare,combine,choose]
    split
    · exact M.mono M.idle_cost (Nat.le_add_left _ _)
    · split
      · exact M.mono rp (Nat.le_add_right _ _)
      · exact M.inv_cost rp

theorem work_poly {n r d : Nat → Nat} (pn : PolyBound n) (pr : PolyBound r) (pd : PolyBound d) :
    PolyBound (fun z ↦ work (n z) (r z) (d z)) :=
  let p := (pn.add (PolyBound.const 1)).mul (pr.add (PolyBound.const 1))
  let a := (PolyBound.const 2).mul
    (((fill_poly pr (PolyBound.const 5)).add pr).add (PolyBound.const 4))
  let b := (PolyBound.const 2).mul ((pr.add pd).add pd)
  ((p.add a).add b).add (PolyBound.const 14)

theorem single_within {v : Fin n → Program A} (good : ∀ i, (v i).Within M.price r)
    (pos : 0 < n) {G : Generator X} {s : Nat}
    (time : ∀ j, ((samples pos (budget v) G).read j).steps ≤ s) :
    (M.single v pos G).Within M.price
      (8 * Nat.clog 2 (samples pos (budget v) G).width +
        (s + work n r M.fee + 2) + 8 + (r+M.fee+M.fee)) := by
  let f := @prepare A X M n (budget v) v
  let L := samples pos (budget v) G
  have le (i : Fin L.width) : ((paid L f).read i).steps ≤ s + work n r M.fee + 2 :=
    Nat.add_le_add_right (Nat.add_le_add (time i) (M.prepare_cost v good (L.get i)).1) _
  exact within (paid L f) (fun a ↦ (f a).value) M.price le
    (fun a ↦ (M.prepare_cost v good a).2)

end Machine

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
