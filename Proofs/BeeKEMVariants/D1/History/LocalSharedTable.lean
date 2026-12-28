module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedLabels

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable {d : ℕ}

abbrev Descriptor (d k : ℕ) := Probe.Row d k × Probe.Bits k

theorem descriptor_count (d k : ℕ) : Fintype.card (Descriptor d k) = (2*d)^k := by
  simp [Descriptor,Probe.Row,Probe.Bits,← mul_pow,Nat.mul_comm]

noncomputable def rowEquiv (d k : ℕ) :
    Descriptor d k ≃ Fin ((2*d)^k) := Fintype.equivFinOfCardEq (descriptor_count d k)

def columns (d k : ℕ) := max 1 ((2*d)^k)

def reader (d k : ℕ) : Fin (columns d k) :=
  ⟨columns d k - 1,by unfold columns; omega⟩

theorem top (i : Fin (columns d k)) : i ≤ reader d k := by
  rw [Fin.le_def]
  dsimp only [reader]
  omega

noncomputable def code (f : Probe.Row d k) (b : Probe.Bits k) : Fin (columns d k) :=
  ((rowEquiv d k) (f,b)).castLE (le_max_right ..)

noncomputable def table (d k : ℕ) : Input (columns d k) (2*d) :=
  fun i ↦ if h : i.val < (2*d)^k then
    let x := (rowEquiv d k).symm ⟨i.val,h⟩
    labels x.1 x.2
  else ∅

theorem code_injective {f f' : Probe.Row d k} {b b' : Probe.Bits k}
    (eq : code f b = code f' b') : f = f' ∧ b = b' := by
  have same : rowEquiv d k (f,b) = rowEquiv d k (f',b') := Fin.ext (congrArg (@Fin.val (columns d k)) eq)
  exact Prod.mk.inj ((rowEquiv d k).injective same)

theorem table_at (f : Probe.Row d k) (b : Probe.Bits k) :
    table d k (code f b) = labels f b := by
  have ok : (code f b).val < (2*d)^k := ((rowEquiv d k) (f,b)).isLt
  rw [table,dite_eq_left ok]
  change labels ((rowEquiv d k).symm (rowEquiv d k (f,b))).1
    ((rowEquiv d k).symm (rowEquiv d k (f,b))).2 = _
  rw [Equiv.symm_apply_apply]

theorem table_count (i : Fin (columns d k)) : (table d k i).card ≤ k := by
  rw [table]
  split
  · exact input_size _ _
  simp

theorem table_mass (d k : ℕ) : mass (table d k) ≤ k*columns d k := by
  have bound (xs : List (Fin (columns d k))) :
      (xs.map fun i ↦ (table d k i).card).sum ≤ k*xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have := table_count i
      omega
  simpa only [mass,List.length_finRange] using bound (List.finRange (columns d k))

end BeeKEMVariants.Dynamic.D1LocalShared
