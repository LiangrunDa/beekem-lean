module

public import Proofs.BeeKEM.Security.CommonCostPrefixMaterial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Cost (Tick)

variable {U : Type} [DecidableEq U] {P : Suite} {m q h : Nat}
    (a : Stock P m q h) (hh : 0 < h) (i : Slot q) (v : Epoch P m q h) (u : U)

def calculate : Tree U P → Tick (Batch.Pair P × Patch P)
  | .node x y _ =>
    let pick := info u x
    let side := if pick.value.1 = none then x else y
    let below := if pick.value.1 = none then calculate y else calculate x
    let next := rise a hh i v (pick.value.2+1) side below.value
    ⟨next.value,pick.steps+below.steps+next.steps+10⟩
  | _ =>
    let z := (a.material hh i v).pair 0
    ⟨(z,⟨z.1,[]⟩),9⟩

theorem calculate_value (t : Tree U P) :
    (calculate a hh i v u t).value = (a.material hh i v).calculate u t := by
  induction t with
  | node _ _ _ l r =>
    simp only [calculate,info_value,Material.calculate,rise_value]
    split <;> simp only [l,r]
  | _ => rfl

def work (N : Nat) := 7*N+80

theorem calculate_steps {t : Tree U P} (perfect : t.Perfect) :
    (calculate a hh i v u t).steps ≤ 2 ^ t.depth * work (count m q h) := by
  induction t with
  | node x y _ l r =>
    have pos := Nat.pow_pos (by decide : 0 < 2) (n := x.depth)
    have top := info_steps u perfect.1
    have hl := l perfect.1
    have hr := r perfect.2.1
    rw [← perfect.2.2] at hr
    simp only [calculate,Tree.depth,Nat.pow_succ]
    split
    · have cost := rise_steps a hh i v ((info u x).value.2+1) perfect.1
        (calculate a hh i v u y).value
      rw [Nat.mul_right_comm _ 2]
      simp only [layerCost,work,Nat.mul_add] at cost hr ⊢
      omega
    · have cost := rise_steps a hh i v ((info u x).value.2+1) perfect.2.1
        (calculate a hh i v u x).value
      rw [← perfect.2.2] at cost
      rw [Nat.mul_right_comm _ 2]
      simp only [layerCost,work,Nat.mul_add] at cost hl ⊢
      omega
  | _ =>
    simp only [calculate,Tree.depth,pow_zero,one_mul,work]
    omega

def updateCost (q N : Nat) := 2 * (q+2) * work N

theorem within {t : Tree U P} (fit : Security.Fits t (q+1)) :
    (calculate a hh i v u t).steps ≤ updateCost q (count m q h) :=
  (calculate_steps a hh i v u fit.perfect).trans (Nat.mul_le_mul_right _ (leaves fit))

theorem update_poly {q N : Nat → Nat} (pq : PolyBound q) (pn : PolyBound N) :
    PolyBound (fun z ↦ updateCost (q z) (N z)) :=
  ((PolyBound.const 2).mul (pq.add (PolyBound.const 2))).mul
    (((PolyBound.const 7).mul pn).add (PolyBound.const 80))

def patch (op : Nat) (u : User m) (t : Tree (User m) P) : Tick (Patch P) :=
  let j := Repeated.slot q op
  match a.earlier j with
  | none => ⟨⟨(a.start u).1,[]⟩,9⟩
  | some epoch =>
    let answer := calculate a hh j epoch u t
    ⟨answer.value.2,answer.steps+9⟩

theorem patch_value (fill : P.SK) (op : Nat) (u : User m) (t : Tree (User m) P) :
    (patch a hh op u t).value = (a.processor hh fill).patch u op t := by
  simp only [patch,Stock.processor]
  cases a.earlier (Repeated.slot q op) <;> simp only [calculate_value]

theorem patch_steps (op : Nat) (u : User m) {t : Tree (User m) P}
    (fit : Security.Fits t (q+1)) :
    (patch a hh op u t).steps ≤ updateCost q (count m q h) + 9 := by
  simp only [patch]
  split
  · exact Nat.le_add_left _ _
  · exact Nat.add_le_add_right (within a hh _ _ u fit) 9

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
